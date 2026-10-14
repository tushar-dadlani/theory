//! Checking with the Lean kernel: arbitrary code, and bilinear matmul certificates.

use std::io::Read;
use std::process::Stdio;
use std::sync::LazyLock;
use std::time::Duration;

use anyhow::{Result, bail};
use regex::Regex;
use serde_json::{Value, json};
use tokio::process::Command;

use crate::index::{Paths, trust};

/// Appended to every submission: report each declaration it added with its axioms
/// (`collectAxioms`, the computation behind `#print axioms`), behind a per-run marker.
const AXIOM_PROBE: &str = r#"

open Lean in
run_meta do
  for (n, _) in (← getEnv).constants.map₂.toList do
    unless n.isInternal do
      let axs ← collectAxioms n
      IO.println s!"MARKER {(Json.mkObj [("name", toJson n.toString),
        ("axioms", toJson (axs.toList.map Name.toString))]).compress}"
"#;

/// Commands that run programs on this machine rather than check proofs.
static UNSAFE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"#eval|run_cmd|run_meta|run_elab|\bIO\.|unsafe|@\[extern|@\[implemented_by").unwrap()
});
static IMPORT: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"(?m)^\s*import\s").unwrap());

/// A random marker the submitted code cannot predict, so it cannot forge the axiom report.
fn marker() -> String {
    let mut b = [0u8; 8];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    format!("TDAXIOMS-{}", b.iter().map(|x| format!("{x:02x}")).collect::<String>())
}

/// Compile Lean code against the library; report every declaration it adds with its
/// axioms and trust label. Without `import` lines, all indexed modules are imported.
pub async fn check(paths: &Paths, modules: &[String], code: &str, timeout_s: u64, allow_eval: bool) -> Value {
    if !allow_eval && UNSAFE.is_match(code) {
        return json!({"status": "refused", "trust": "error",
            "messages": "code uses #eval/run_*/IO/unsafe; these run programs on the server"});
    }
    let mut full = String::new();
    if !IMPORT.is_match(code) {
        for m in modules {
            full += &format!("import {m}\n");
        }
        full.push('\n');
    }
    let mark = marker();
    full += code;
    full += &AXIOM_PROBE.replace("MARKER", &mark);
    let tmp = match tempfile::tempdir() {
        Ok(t) => t,
        Err(e) => return json!({"status": "error", "trust": "error", "messages": e.to_string()}),
    };
    let src = tmp.path().join("Candidate.lean");
    if let Err(e) = std::fs::write(&src, &full) {
        return json!({"status": "error", "trust": "error", "messages": e.to_string()});
    }
    let child = Command::new("lake")
        .args(["env", "lean"])
        .arg(&src)
        .current_dir(&paths.lean_dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true)
        .output();
    let out = match tokio::time::timeout(Duration::from_secs(timeout_s), child).await {
        Err(_) => {
            return json!({"status": "timeout", "trust": "error",
                "messages": format!("no answer from Lean within {timeout_s}s")});
        }
        Ok(Err(e)) => return json!({"status": "error", "trust": "error", "messages": e.to_string()}),
        Ok(Ok(o)) => o,
    };
    let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    let src_s = src.to_string_lossy().into_owned();
    let prefix = format!("{mark} ");
    let (mut decls, mut msgs) = (Vec::new(), Vec::new());
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(&prefix) {
            if let Ok(mut d) = serde_json::from_str::<Value>(rest) {
                let axs: Vec<String> = serde_json::from_value(d["axioms"].clone()).unwrap_or_default();
                d["trust"] = json!(trust(&axs));
                decls.push(d);
            }
        } else {
            msgs.push(line.replace(&src_s, "<input>"));
        }
    }
    let errors = !out.status.success() || msgs.iter().any(|m| m.contains(": error"));
    let has = |t: &str| decls.iter().any(|d| d["trust"] == t);
    let overall = if errors {
        "error"
    } else if has("sorry") {
        "sorry"
    } else if has("extra-axioms") {
        "extra-axioms"
    } else {
        "kernel-checked"
    };
    json!({"status": if errors { "error" } else { "ok" }, "trust": overall,
           "declarations": decls, "messages": msgs.join("\n").trim()})
}

type Tensor = Vec<Vec<Vec<i64>>>;

fn shape(t: &Tensor, a: usize, b: usize, c: usize, what: &str) -> Result<()> {
    let ok = t.len() == a && t.iter().all(|m| m.len() == b && m.iter().all(|r| r.len() == c));
    if !ok {
        bail!("{what} must be an integer array of shape [{a}][{b}][{c}]");
    }
    Ok(())
}

fn table(t: &Tensor) -> String {
    let vec = |xs: Vec<String>| format!("![{}]", xs.join(", "));
    vec(t.iter()
        .map(|m| vec(m.iter().map(|r| vec(r.iter().map(|x| x.to_string()).collect())).collect()))
        .collect())
}

/// Check a rank-r scheme for n×m times m×p: the Brent equations directly (`evidence`), then
/// a Lean certificate checked by `decide +kernel` (`kernel-checked`): it proves the scheme
/// computes A·B over every ring.
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)] // i, j, k, l, a, b index the Brent equations
pub async fn check_bilinear(paths: &Paths, n: usize, m: usize, p: usize, u: &Tensor, v: &Tensor,
                            w: &Tensor, lean: bool, timeout_s: u64) -> Result<Value> {
    let r = u.len();
    shape(u, r, n, m, "U")?;
    shape(v, r, m, p, "V")?;
    shape(w, r, n, p, "W")?;
    let mut bad = Vec::new();
    for i in 0..n {
        for j in 0..m {
            for k in 0..m {
                for l in 0..p {
                    for a in 0..n {
                        for b in 0..p {
                            let s: i64 = (0..r).map(|t| u[t][i][j] * v[t][k][l] * w[t][a][b]).sum();
                            let d = (j == k && i == a && l == b) as i64;
                            if s != d {
                                bad.push(json!({"i": i, "j": j, "k": k, "l": l, "a": a, "b": b,
                                                "sum": s, "want": d}));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut out = json!({"shape": [n, m, p], "rank": r, "brent_failures": bad.len(),
                         "first_failures": bad.iter().take(5).collect::<Vec<_>>()});
    if !bad.is_empty() || !lean {
        out["trust"] = json!(if bad.is_empty() { "evidence" } else { "error" });
        return Ok(out);
    }
    let cert = format!(
        "import TDLean.Inference.Bilinear

namespace TDLean.Inference.Bilinear

/-- Candidate ⟨{n},{m},{p}⟩ scheme of rank {r}, submitted through the MCP server. -/
def cand : Bilinear {n} {m} {p} {r} where
  U := {U}
  V := {V}
  W := {W}

set_option maxRecDepth 100000 in
theorem cand_brent : cand.Brent := brentB_sound _ (by decide +kernel)

theorem cand_correct {{R : Type*}} [Ring R]
    (A : Matrix (Fin {n}) (Fin {m}) R) (B : Matrix (Fin {m}) (Fin {p}) R) :
    cand.apply A B = A * B :=
  apply_eq_mul cand cand_brent A B

end TDLean.Inference.Bilinear
",
        U = table(u),
        V = table(v),
        W = table(w)
    );
    let res = check(paths, &[], &cert, timeout_s, false).await;
    out["trust"] = res["trust"].clone();
    out["lean"] = res;
    out["certificate"] = json!(cert);
    Ok(out)
}
