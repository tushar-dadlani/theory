//! The index: every TDLean declaration as the Lean kernel sees it.
//!
//! `build` runs `ExportIndex.lean.body` (prefixed with the imports) through `lake env lean`,
//! then adds reverse edges (`used_by`) and a trust label per declaration. Lookups (`search`,
//! `statement`, `depends`) read the resulting `mcp/index.json`.
//!
//! Besides declarations the exporter records the mathematical structure: per declaration the
//! theory it inhabits (instance / equiv / hom / operation / translation / construction), the
//! classes it assumes and the mathlib concepts it mentions; and the theories themselves
//! (every structure/class referenced, closed under `extends`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, bail};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

/// The three axioms every mathlib proof may use.
pub const STANDARD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub fn trust(axioms: &[String]) -> &'static str {
    if axioms.iter().any(|a| a == "sorryAx") {
        "sorry"
    } else if axioms.iter().all(|a| STANDARD.contains(&a.as_str())) {
        "kernel-checked"
    } else {
        "extra-axioms"
    }
}

/// Repository locations, all derived from the worktree root.
#[derive(Clone, Debug)]
pub struct Paths {
    pub root: PathBuf,
    pub lean_dir: PathBuf,
    pub mcp_dir: PathBuf,
    pub index: PathBuf,
}

impl Paths {
    /// `TD_ROOT` if set, else the worktree this crate was built in.
    pub fn discover() -> Paths {
        let root = std::env::var_os("TD_ROOT").map(PathBuf::from).unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
        });
        Paths {
            lean_dir: root.join("lean"),
            mcp_dir: root.join("mcp"),
            index: root.join("mcp/index.json"),
            root,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Decl {
    pub name: String,
    pub kind: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub doc: String,
    pub module: String,
    pub line: u64,
    pub end_line: u64,
    pub axioms: Vec<String>,
    pub uses: Vec<String>,
    #[serde(default)]
    pub used_by: Vec<String>,
    #[serde(default)]
    pub trust: String,
    #[serde(default)]
    pub file: String,
    /// The structure/class this declaration defines: `class`, `fields`, `extends`.
    #[serde(default)]
    pub structure: Value,
    /// The theory this def/instance inhabits: `theory`, `role`, `args` (+ `source`/`target`
    /// for maps, `from` for translations).
    #[serde(default)]
    pub inhabits: Value,
    /// Classes among the instance arguments: `{class, binder}`.
    #[serde(default)]
    pub assumes: Vec<Value>,
    /// Mathlib concepts in the statement.
    #[serde(default)]
    pub mentions: Vec<String>,
}

impl Decl {
    /// The Lean type, cut to a readable length for listings.
    pub fn type_short(&self) -> String {
        let t: String = self.ty.split_whitespace().collect::<Vec<_>>().join(" ");
        if t.chars().count() > 160 { t.chars().take(160).collect::<String>() + " …" } else { t }
    }
}

/// A structure or class: one of ours, or a mathlib one our declarations reach.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Theory {
    pub name: String,
    pub class: bool,
    pub module: String,
    pub local: bool,
    pub extends: Vec<String>,
    pub fields: Vec<String>,
    pub doc: String,
}

#[derive(Serialize, Deserialize)]
struct IndexFile {
    modules: Vec<String>,
    decls: Vec<Decl>,
    #[serde(default)]
    theories: Vec<Theory>,
}

pub struct Index {
    pub modules: Vec<String>,
    pub decls: Vec<Decl>,
    pub theories: Vec<Theory>,
    by_name: HashMap<String, usize>,
    reach: HashMap<String, HashSet<String>>,
}

impl Index {
    pub fn load(path: &Path) -> Result<Index> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("{} missing: run `td-mcp index` first", path.display()))?;
        let f: IndexFile = serde_json::from_str(&text)?;
        Ok(Index::new(f.modules, f.decls, f.theories))
    }

    fn new(modules: Vec<String>, decls: Vec<Decl>, theories: Vec<Theory>) -> Index {
        let by_name = decls.iter().enumerate().map(|(i, d)| (d.name.clone(), i)).collect();
        let mut ix = Index { modules, decls, theories, by_name, reach: HashMap::new() };
        ix.reach = ix.closure();
        ix
    }

    pub fn get(&self, name: &str) -> Option<&Decl> {
        self.by_name.get(name).map(|&i| &self.decls[i])
    }

    /// Exact name, else every declaration whose name ends with `.name`.
    pub fn resolve(&self, name: &str) -> Vec<String> {
        if self.by_name.contains_key(name) {
            return vec![name.to_string()];
        }
        let suffix = format!(".{name}");
        let mut v: Vec<String> =
            self.decls.iter().filter(|d| d.name.ends_with(&suffix)).map(|d| d.name.clone()).collect();
        v.sort();
        v
    }

    pub fn one(&self, name: &str) -> Result<&Decl> {
        let hits = self.resolve(name);
        match hits.len() {
            0 => bail!("no declaration named {name:?}; try search"),
            1 => Ok(self.get(&hits[0]).unwrap()),
            _ => bail!("{name:?} is ambiguous: {hits:?}"),
        }
    }

    /// Transitive `uses` closure of every declaration.
    fn closure(&self) -> HashMap<String, HashSet<String>> {
        fn go(ix: &Index, n: &str, memo: &mut HashMap<String, HashSet<String>>) -> HashSet<String> {
            if let Some(s) = memo.get(n) {
                return s.clone();
            }
            memo.insert(n.to_string(), HashSet::new()); // guards against cycles
            let mut acc = HashSet::new();
            if let Some(d) = ix.get(n) {
                for u in &d.uses {
                    acc.insert(u.clone());
                    acc.extend(go(ix, u, memo));
                }
            }
            memo.insert(n.to_string(), acc.clone());
            acc
        }
        let mut memo = HashMap::new();
        for d in &self.decls {
            go(self, &d.name, &mut memo);
        }
        memo
    }

    /// Does `b` depend (transitively) on `a`?
    pub fn reaches(&self, b: &str, a: &str) -> bool {
        self.reach.get(b).is_some_and(|s| s.contains(a))
    }

    pub fn trust_counts(&self) -> Vec<(String, usize)> {
        let mut m: HashMap<String, usize> = HashMap::new();
        for d in &self.decls {
            *m.entry(d.trust.clone()).or_default() += 1;
        }
        let mut v: Vec<_> = m.into_iter().collect();
        v.sort();
        v
    }

    // ── Lookups ──────────────────────────────────────────────────────────────

    fn summary(d: &Decl) -> Value {
        json!({"name": d.name, "kind": d.kind, "type": d.ty, "trust": d.trust, "file": d.file,
               "line": d.line, "doc": d.doc.trim().split("\n\n").next().unwrap_or("")})
    }

    /// Rank declarations by query words in the name (×3), docstring (×2), type (×1).
    pub fn search(&self, query: &str, kind: Option<&str>, limit: usize) -> Value {
        let q = query.to_lowercase();
        let words: Vec<&str> =
            q.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).collect();
        let mut scored: Vec<(usize, bool, &Decl)> = Vec::new();
        for d in &self.decls {
            if kind.is_some_and(|k| k != d.kind) {
                continue;
            }
            let (name, doc, ty) = (d.name.to_lowercase(), d.doc.to_lowercase(), d.ty.to_lowercase());
            let mut score: usize = words
                .iter()
                .map(|w| {
                    3 * name.contains(w) as usize + 2 * doc.contains(w) as usize + ty.contains(w) as usize
                })
                .sum();
            if name.contains(&q) {
                score += 5;
            }
            if score > 0 {
                scored.push((score, d.kind == "theorem", d));
            }
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.2.name.cmp(&b.2.name)));
        Value::Array(scored.iter().take(limit).map(|(_, _, d)| Index::summary(d)).collect())
    }

    /// Full record of one declaration, optionally with its Lean source.
    pub fn statement(&self, root: &Path, name: &str, with_source: bool) -> Result<Value> {
        let d = self.one(name)?;
        let mut v = serde_json::to_value(d)?;
        if with_source && d.line > 0 {
            let text = std::fs::read_to_string(root.join(&d.file))?;
            let lines: Vec<&str> = text.lines().collect();
            let mut lo = (d.line - 1) as usize;
            // pull in the docstring directly above the declaration
            while lo > 0 && !lines[lo - 1].trim().is_empty()
                && !lines[lo - 1].starts_with("theorem") && !lines[lo - 1].starts_with("def")
            {
                lo -= 1;
            }
            let hi = (d.end_line as usize).min(lo + 120).min(lines.len());
            v["source"] = json!(lines[lo..hi].join("\n"));
        }
        Ok(v)
    }

    /// Declarations `name` uses (or that use it), up to `depth` hops.
    pub fn depends(&self, name: &str, direction: &str, depth: usize) -> Result<Value> {
        if direction != "uses" && direction != "used_by" {
            bail!("direction must be \"uses\" or \"used_by\"");
        }
        let root = self.one(name)?.name.clone();
        let mut seen: HashSet<String> = HashSet::from([root.clone()]);
        let mut frontier = vec![root.clone()];
        let mut layers = Vec::new();
        for _ in 0..depth {
            let next: BTreeSet<String> = frontier
                .iter()
                .flat_map(|n| {
                    let d = self.get(n).unwrap();
                    if direction == "uses" { d.uses.clone() } else { d.used_by.clone() }
                })
                .filter(|m| !seen.contains(m))
                .collect();
            if next.is_empty() {
                break;
            }
            seen.extend(next.iter().cloned());
            layers.push(
                next.iter()
                    .map(|n| {
                        let mut s = Index::summary(self.get(n).unwrap());
                        s["doc"] = json!("");
                        s
                    })
                    .collect::<Vec<_>>(),
            );
            frontier = next.into_iter().collect();
        }
        Ok(json!({"root": root, "direction": direction, "layers": layers}))
    }
}

// ── Building the index from Lean ─────────────────────────────────────────────

/// Modules under `lean/TDLean/<dir>/` (recursively) for each dir, or under all of
/// `lean/TDLean/` when `dirs` is empty; sorted.
pub fn modules(paths: &Paths, dirs: &[String]) -> Result<Vec<String>> {
    fn walk(dir: &Path, prefix: &str, mods: &mut BTreeSet<String>) -> Result<()> {
        for e in std::fs::read_dir(dir).with_context(|| format!("no directory {}", dir.display()))? {
            let p = e?.path();
            let stem = p.file_stem().unwrap().to_string_lossy().into_owned();
            if p.is_dir() {
                walk(&p, &format!("{prefix}.{stem}"), mods)?;
            } else if p.extension().is_some_and(|x| x == "lean") {
                mods.insert(format!("{prefix}.{stem}"));
            }
        }
        Ok(())
    }
    let mut mods = BTreeSet::new();
    let base = paths.lean_dir.join("TDLean");
    if dirs.is_empty() {
        walk(&base, "TDLean", &mut mods)?;
    }
    for dir in dirs {
        walk(&base.join(dir.replace('.', "/")), &format!("TDLean.{dir}"), &mut mods)?;
    }
    Ok(mods.into_iter().collect())
}

pub fn build(paths: &Paths, dirs: &[String]) -> Result<String> {
    let mods = modules(paths, dirs)?;
    let body = std::fs::read_to_string(paths.mcp_dir.join("ExportIndex.lean.body"))?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("Export.lean");
    let out = tmp.path().join("decls.jsonl");
    let imports: String = mods.iter().map(|m| format!("import {m}\n")).collect();
    std::fs::write(&src, imports + &body)?;
    let r = Command::new("lake")
        .args(["env", "lean"])
        .arg(&src)
        .current_dir(&paths.lean_dir)
        .env("TD_INDEX_OUT", &out)
        .output()
        .context("running lake")?;
    if !r.status.success() {
        return Err(anyhow!(
            "export failed:\n{}\n{}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    let (mut decls, mut theories) = (Vec::<Decl>::new(), Vec::<Theory>::new());
    for line in std::fs::read_to_string(&out)?.lines() {
        let v: Value = serde_json::from_str(line)?;
        if v["record"] == "theory" {
            theories.push(serde_json::from_value(v)?);
        } else {
            decls.push(serde_json::from_value(v)?);
        }
    }
    theories.sort_by(|a, b| (!a.local, &a.name).cmp(&(!b.local, &b.name)));
    let names: HashSet<String> = decls.iter().map(|d| d.name.clone()).collect();
    let mut used_by: HashMap<String, Vec<String>> = HashMap::new();
    for d in &mut decls {
        d.uses.retain(|u| names.contains(u));
        d.uses.sort();
        d.trust = trust(&d.axioms).to_string();
        d.file = format!("lean/{}.lean", d.module.replace('.', "/"));
        for u in &d.uses {
            used_by.entry(u.clone()).or_default().push(d.name.clone());
        }
    }
    for d in &mut decls {
        let mut v = used_by.remove(&d.name).unwrap_or_default();
        v.sort();
        d.used_by = v;
    }
    decls.sort_by(|a, b| (&a.module, a.line).cmp(&(&b.module, b.line)));
    let ix = Index::new(mods.clone(), decls, theories);
    let file = IndexFile { modules: mods, decls: ix.decls.clone(), theories: ix.theories.clone() };
    std::fs::write(&paths.index, serde_json::to_string(&file)?)?;
    let counts: Vec<String> = ix.trust_counts().iter().map(|(k, v)| format!("{v} {k}")).collect();
    Ok(format!(
        "wrote {}: {} declarations, {} modules, {} theories ({} ours); {}",
        paths.index.strip_prefix(&paths.root).unwrap_or(&paths.index).display(),
        ix.decls.len(),
        ix.modules.len(),
        ix.theories.len(),
        ix.theories.iter().filter(|t| t.local).count(),
        counts.join(", ")
    ))
}
