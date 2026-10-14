//! Inventory of the Coq/Rocq development per top-level directory: the migration baseline.
//!
//! From tracked `*.v` files with (nested) comments stripped -- a line-based scan, not a Coq
//! parse:
//!   results      Theorem/Lemma/Corollary/Proposition/Fact/Remark/Example
//!   admitted     `Admitted.` -- proofs left unfinished
//!   axioms       global Axiom/Parameter/Conjecture (and plurals): assumptions every
//!                downstream result inherits
//!   section_hyp  Hypothesis/Variable inside sections: ordinary arguments once the section
//!                closes, so NOT assumptions of the development

use std::collections::BTreeMap;
use std::process::Command;
use std::sync::LazyLock;

use anyhow::Result;
use regex::Regex;

use crate::index::Paths;

const COLS: [&str; 6] = ["files", "lines", "results", "admitted", "axioms", "section_hyp"];

static PATTERNS: LazyLock<[(&str, Regex); 4]> = LazyLock::new(|| {
    let re = |s: &str| Regex::new(s).unwrap();
    [
        ("results", re(r"(?m)^\s*(?:Local\s+|Global\s+)?(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s")),
        ("admitted", re(r"\bAdmitted\s*\.")),
        ("axioms", re(r"(?m)^\s*(?:Local\s+|Global\s+)?(?:Axiom|Axioms|Parameter|Parameters|Conjecture)\s")),
        ("section_hyp", re(r"(?m)^\s*(?:Hypothesis|Hypotheses|Variable|Variables)\s")),
    ]
});

/// Remove Coq comments, which nest: `(* a (* b *) c *)`. Newlines are kept so `^` anchors work.
pub fn strip_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut depth, mut i) = (Vec::with_capacity(b.len()), 0usize, 0usize);
    while i < b.len() {
        if b[i] == b'(' && b.get(i + 1) == Some(&b'*') {
            depth += 1;
            i += 2;
        } else if depth > 0 && b[i] == b'*' && b.get(i + 1) == Some(&b')') {
            depth -= 1;
            i += 2;
            out.push(b' ');
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i]);
            }
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

pub fn inventory(paths: &Paths) -> Result<BTreeMap<String, BTreeMap<&'static str, usize>>> {
    let out = Command::new("git").args(["ls-files", "*.v"]).current_dir(&paths.root).output()?;
    let mut rows: BTreeMap<String, BTreeMap<&'static str, usize>> = BTreeMap::new();
    for f in String::from_utf8_lossy(&out.stdout).lines() {
        let Ok(bytes) = std::fs::read(paths.root.join(f)) else { continue };
        let src = String::from_utf8_lossy(&bytes);
        let top = f.split_once('/').map_or(".", |(t, _)| t).to_string();
        let row = rows.entry(top).or_default();
        *row.entry("files").or_default() += 1;
        *row.entry("lines").or_default() += src.matches('\n').count();
        let body = strip_comments(&src);
        for (k, re) in PATTERNS.iter() {
            *row.entry(k).or_default() += re.find_iter(&body).count();
        }
    }
    Ok(rows)
}

/// A directory is retired (ported to Lean, kept for reference) when it holds `RETIRED.md`.
pub fn is_retired(paths: &Paths, dir: &str) -> bool {
    paths.root.join(dir).join("RETIRED.md").exists()
}

fn thousands(n: usize) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// The inventory as a Markdown table, largest directories first.
pub fn table(paths: &Paths) -> Result<String> {
    let inv = inventory(paths)?;
    let mut rows: Vec<_> = inv.iter().collect();
    rows.sort_by_key(|(_, r)| std::cmp::Reverse(r.get("lines").copied().unwrap_or(0)));
    let mut out = format!("| directory | {} |\n|---|{}\n", COLS.join(" | "), "---:|".repeat(COLS.len()));
    let mut tot = [0usize; 6];
    for (d, r) in rows {
        let cells: Vec<String> = COLS.iter().enumerate().map(|(i, c)| {
            let v = r.get(c).copied().unwrap_or(0);
            tot[i] += v;
            thousands(v)
        }).collect();
        let retired = if is_retired(paths, d) { " (retired)" } else { "" };
        out += &format!("| `{d}`{retired} | {} |\n", cells.join(" | "));
    }
    let cells: Vec<String> = tot.iter().map(|v| format!("**{}**", thousands(*v))).collect();
    out += &format!("| **total** | {} |\n", cells.join(" | "));
    Ok(out)
}
