//! Migration coverage: which Coq results have a Lean counterpart.
//!
//! The link is the `ORACLE:` convention (`TDLean.Basic`): a Lean docstring or comment naming
//! the Coq file and result it re-verifies, in any of the forms the library uses:
//!
//!   ORACLE: number-theory/adelic_padic.v : crt_adelic_iso
//!   ORACLE: `ChebyshevPrime.v:268 chebyshev_theorem`
//!   ORACLE: `spectral-theory/ChebyshevPrime.v` (`theta`, `psi`, `theta_le_psi`)
//!
//! For each `.v` token on an ORACLE line, the identifiers right after it are the Coq names.
//! A link belongs to the first Lean declaration starting at most 15 lines below it (its
//! docstring), else to the module. A Coq result counts as covered when some link names it.
//! Coverage says a counterpart exists, not that it is equivalent: the Lean statement is the
//! one to read (and its trust label says whether it is proved).

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::LazyLock;

use anyhow::Result;
use regex::Regex;
use serde_json::{Value, json};

use crate::index::{Index, Paths};
use crate::inventory::{is_retired, strip_comments};

static VFILE: LazyLock<Regex> = LazyLock::new(|| {
    // a .v path, optionally `:line`, then the names: `: a, b`, ` a`, ` (`a`, `b`)`
    Regex::new(r"([A-Za-z0-9_./-]+\.v)`?(?::\d+)?((?:[\s:(`,/]+[A-Za-z_][A-Za-z0-9_']*`?)*)").unwrap()
});
static IDENT: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"[A-Za-z_][A-Za-z0-9_']*").unwrap());
static RESULT: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^\s*(?:Local\s+|Global\s+)?(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s+([A-Za-z_][A-Za-z0-9_']*)").unwrap()
});
/// Words that follow a file name in prose rather than name a result.
const STOP: [&str; 12] = ["the", "and", "there", "which", "is", "for", "proves", "proved", "with", "as",
                          "lines", "this"];

pub struct Link {
    pub lean_file: String,
    pub line: usize,
    pub decl: Option<String>,
    pub coq_file: String,
    pub names: Vec<String>,
}

fn coq_files(paths: &Paths) -> Result<Vec<String>> {
    let out = Command::new("git").args(["ls-files", "*.v"]).current_dir(&paths.root).output()?;
    Ok(String::from_utf8_lossy(&out.stdout).lines().map(String::from).collect())
}

/// `INFMonoid.v` or `spectral-theory/INFMonoid.v` → the tracked path, if unambiguous.
fn resolve(token: &str, files: &[String]) -> String {
    let hits: Vec<&String> = files.iter()
        .filter(|f| *f == token || f.ends_with(&format!("/{token}")))
        .collect();
    if hits.len() == 1 { hits[0].clone() } else { token.to_string() }
}

/// Every ORACLE link in the Lean sources.
pub fn links(paths: &Paths, ix: &Index) -> Result<Vec<Link>> {
    let files = coq_files(paths)?;
    let mut out = Vec::new();
    let mut by_file: BTreeMap<&str, Vec<(u64, &str)>> = BTreeMap::new();
    for d in &ix.decls {
        by_file.entry(d.file.as_str()).or_default().push((d.line, d.name.as_str()));
    }
    let mut stack = vec![paths.lean_dir.join("TDLean")];
    while let Some(dir) = stack.pop() {
        for e in std::fs::read_dir(&dir)? {
            let p = e?.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            if p.extension().is_none_or(|x| x != "lean") {
                continue;
            }
            let rel = p.strip_prefix(&paths.root).unwrap_or(&p).to_string_lossy().into_owned();
            let text = std::fs::read_to_string(&p)?;
            for (i, line) in text.lines().enumerate() {
                if !line.contains("ORACLE") || line.contains("NO COQ ORACLE") {
                    continue;
                }
                let lno = i + 1;
                let decl = by_file.get(rel.as_str()).and_then(|v| {
                    v.iter().filter(|(l, _)| *l as usize >= lno && (*l as usize) - lno <= 15)
                        .min_by_key(|(l, _)| *l).map(|(_, n)| n.to_string())
                });
                for c in VFILE.captures_iter(line) {
                    let names: Vec<String> = IDENT.find_iter(c.get(2).map_or("", |m| m.as_str()))
                        .map(|m| m.as_str().to_string())
                        .take_while(|w| !STOP.contains(&w.as_str()))
                        .collect();
                    out.push(Link { lean_file: rel.clone(), line: lno, decl: decl.clone(),
                                    coq_file: resolve(&c[1], &files), names });
                }
            }
        }
    }
    Ok(out)
}

/// Result names declared in a Coq file (comments stripped).
fn results(paths: &Paths, file: &str) -> Vec<String> {
    let Ok(bytes) = std::fs::read(paths.root.join(file)) else { return Vec::new() };
    let body = strip_comments(&String::from_utf8_lossy(&bytes));
    RESULT.captures_iter(&body).map(|c| c[1].to_string()).collect()
}

/// Per Coq file under `dir` (all tracked `.v` files if `dir` is empty): results, which have
/// a Lean counterpart (and where), and which do not.
pub fn coverage(paths: &Paths, ix: &Index, dir: &str) -> Result<Value> {
    let links = links(paths, ix)?;
    let mut target: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    let mut linked_files: BTreeSet<&str> = BTreeSet::new();
    for l in &links {
        linked_files.insert(&l.coq_file);
        let lean = l.decl.clone().unwrap_or_else(|| format!("{}:{}", l.lean_file, l.line));
        for n in &l.names {
            target.entry((&l.coq_file, n)).or_default().push(lean.clone());
        }
    }
    let prefix = if dir.is_empty() { String::new() } else { format!("{}/", dir.trim_end_matches('/')) };
    let mut rows = Vec::new();
    let mut per_dir: BTreeMap<String, [usize; 4]> = BTreeMap::new();
    for f in coq_files(paths)?.iter().filter(|f| f.starts_with(&prefix)) {
        let res = results(paths, f);
        let covered: Vec<Value> = res.iter()
            .filter_map(|n| target.get(&(f.as_str(), n.as_str())).map(|t| json!({"coq": n, "lean": t})))
            .collect();
        let missing: Vec<&String> = res.iter()
            .filter(|n| !target.contains_key(&(f.as_str(), n.as_str())))
            .collect();
        let top = f.split_once('/').map_or(".", |(t, _)| t).to_string();
        let e = per_dir.entry(top).or_default();
        e[0] += 1;
        e[1] += res.len();
        e[2] += covered.len();
        e[3] += (linked_files.contains(f.as_str()) && missing.is_empty()) as usize;
        if !dir.is_empty() {
            rows.push(json!({"file": f, "results": res.len(), "covered": covered.len(),
                             "linked": linked_files.contains(f.as_str()),
                             "missing": missing, "links": covered}));
        }
    }
    let dirs: Vec<Value> = per_dir.iter()
        .filter(|(_, v)| !dir.is_empty() || v[2] > 0)
        .map(|(d, v)| json!({"dir": d, "files": v[0], "results": v[1], "covered": v[2],
                             "files_complete": v[3], "retired": is_retired(paths, d)}))
        .collect();
    let (tr, tc) = per_dir.values().fold((0, 0), |a, v| (a.0 + v[1], a.1 + v[2]));
    Ok(json!({"scope": if dir.is_empty() { "all" } else { dir }, "results": tr, "covered": tc,
              "directories": dirs, "files": rows, "links": links.len(),
              "note": "covered = some Lean declaration's ORACLE names it; read the Lean \
                       statement and trust label for what is actually proved"}))
}

/// Markdown summary for the CLI.
pub fn table(paths: &Paths, ix: &Index, dir: &str) -> Result<String> {
    let v = coverage(paths, ix, dir)?;
    let mut out = format!("Coq results with a Lean counterpart: {} of {} ({} ORACLE links)\n\n",
                          v["covered"], v["results"], v["links"]);
    if dir.is_empty() {
        out += "| directory | files | results | covered | files complete |\n|---|---:|---:|---:|---:|\n";
        for d in v["directories"].as_array().into_iter().flatten() {
            let r = if d["retired"] == true { " (retired)" } else { "" };
            out += &format!("| `{}`{r} | {} | {} | {} | {} |\n", d["dir"].as_str().unwrap_or(""), d["files"],
                            d["results"], d["covered"], d["files_complete"]);
        }
    } else {
        out += "| file | results | covered | missing |\n|---|---:|---:|---|\n";
        for f in v["files"].as_array().into_iter().flatten() {
            let miss: Vec<&str> = f["missing"].as_array().into_iter().flatten().filter_map(|x| x.as_str()).collect();
            let shown = if miss.len() > 6 { format!("{} … (+{})", miss[..6].join(", "), miss.len() - 6) }
                        else { miss.join(", ") };
            out += &format!("| `{}` | {} | {} | {} |\n", f["file"].as_str().unwrap_or(""), f["results"],
                            f["covered"], shown);
        }
    }
    Ok(out)
}
