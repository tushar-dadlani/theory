//! The theory graph: theories, the declarations that inhabit them, and the edges between.
//!
//! Nodes are theories (structures/classes, ours and mathlib's), declarations, and mathlib
//! concepts mentioned in statements. Edges, all read out of the index:
//!
//!   T  --extends-->      P     structure/class inheritance
//!   d  --<role>-->       T     d inhabits T: instance, equiv, hom, operation, translation,
//!                               construction
//!   d  --from-->         F     a translation d takes F's objects (to its theory)
//!   d  --assumes-->      C     d has an instance argument [C ..]
//!   d  --mentions-->     m     m occurs in d's statement
//!   d  --uses-->         u     d's definition/proof refers to u
//!
//! A result assuming C holds for every model of every theory that extends C: a theorem
//! about every `CommRing` holds for every `Field`. `theory` reports that inherited reach.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};

use anyhow::{Result, bail};
use serde_json::{Value, json};

use crate::index::{Decl, Index, Theory};

pub struct Edge {
    pub from: String,
    pub to: String,
    pub label: String,
}

pub struct Graph<'a> {
    ix: &'a Index,
    theories: HashMap<&'a str, &'a Theory>,
    edges: Vec<Edge>,
    /// node -> indices of the edges touching it (either end)
    adj: HashMap<String, Vec<usize>>,
}

/// `TDLean.Omega.Alg` -> `Omega.Alg`: names as a reader wants them.
pub fn short(n: &str) -> &str {
    n.strip_prefix("TDLean.").unwrap_or(n)
}

fn first_para(s: &str) -> &str {
    s.trim().split("\n\n").next().unwrap_or("")
}

/// The top-level directory of a TDLean module: `TDLean.Omega.Bini` -> `Omega`.
pub fn area(module: &str) -> &str {
    module.split('.').nth(1).unwrap_or(module)
}

impl<'a> Graph<'a> {
    pub fn new(ix: &'a Index) -> Graph<'a> {
        let theories: HashMap<&str, &Theory> = ix.theories.iter().map(|t| (t.name.as_str(), t)).collect();
        let mut g = Graph { ix, theories, edges: Vec::new(), adj: HashMap::new() };
        for t in &ix.theories {
            for p in &t.extends {
                g.edge(&t.name, p, "extends");
            }
        }
        for d in &ix.decls {
            if let Some(th) = d.inhabits["theory"].as_str() {
                g.edge(&d.name, th, d.inhabits["role"].as_str().unwrap_or("inhabits"));
                for f in d.inhabits["from"].as_array().into_iter().flatten() {
                    g.edge(&d.name, f.as_str().unwrap_or(""), "from");
                }
            }
            for a in &d.assumes {
                g.edge(&d.name, a["class"].as_str().unwrap_or(""), "assumes");
            }
            for m in &d.mentions {
                g.edge(&d.name, m, "mentions");
            }
            for u in &d.uses {
                g.edge(&d.name, u, "uses");
            }
        }
        g
    }

    fn edge(&mut self, from: &str, to: &str, label: &str) {
        if from.is_empty() || to.is_empty() || from == to {
            return;
        }
        let i = self.edges.len();
        self.edges.push(Edge { from: from.into(), to: to.into(), label: label.into() });
        self.adj.entry(from.into()).or_default().push(i);
        self.adj.entry(to.into()).or_default().push(i);
    }

    fn kind(&self, n: &str) -> &'static str {
        if self.theories.contains_key(n) {
            "theory"
        } else if self.ix.get(n).is_some() {
            "decl"
        } else {
            "concept"
        }
    }

    fn degree(&self, n: &str) -> usize {
        self.adj.get(n).map_or(0, |v| v.len())
    }

    /// A node by exact name; else a theory by last component(s) (`Field`, `Omega.Alg`); else
    /// a declaration by unique suffix.
    pub fn resolve(&self, name: &str) -> Result<String> {
        if self.adj.contains_key(name) || self.theories.contains_key(name) || self.ix.get(name).is_some() {
            return Ok(name.to_string());
        }
        let suffix = format!(".{name}");
        let mut th: Vec<&str> =
            self.theories.keys().copied().filter(|t| t.ends_with(&suffix)).collect();
        th.sort();
        match th.len() {
            1 => return Ok(th[0].to_string()),
            n if n > 1 => bail!("{name:?} is ambiguous among theories: {th:?}"),
            _ => {}
        }
        Ok(self.ix.one(name)?.name.clone())
    }

    fn theory(&self, name: &str) -> Result<&'a Theory> {
        let n = self.resolve(name)?;
        match self.theories.get(n.as_str()) {
            Some(t) => Ok(t),
            None => bail!("{n} is a {}, not a theory (structure/class); try neighborhood", self.kind(&n)),
        }
    }

    /// Every theory `t` extends, transitively (not including `t`).
    pub fn ancestors(&self, t: &str) -> Vec<String> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![t.to_string()];
        while let Some(x) = todo.pop() {
            for p in self.theories.get(x.as_str()).map(|t| t.extends.clone()).unwrap_or_default() {
                if seen.insert(p.clone()) {
                    todo.push(p);
                }
            }
        }
        seen.into_iter().collect()
    }

    fn children(&self, t: &str) -> Vec<String> {
        let mut v: Vec<String> = self.ix.theories.iter()
            .filter(|c| c.extends.iter().any(|p| p == t))
            .map(|c| c.name.clone())
            .collect();
        v.sort();
        v
    }

    fn descendants(&self, t: &str) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![t.to_string()];
        while let Some(x) = todo.pop() {
            for c in self.children(&x) {
                if seen.insert(c.clone()) {
                    todo.push(c);
                }
            }
        }
        seen
    }

    fn inhabitants(&self, t: &str) -> Vec<&'a Decl> {
        self.ix.decls.iter().filter(|d| d.inhabits["theory"] == t).collect()
    }

    fn assumers(&self, t: &str) -> Vec<&'a Decl> {
        self.ix.decls.iter().filter(|d| d.assumes.iter().any(|a| a["class"] == t)).collect()
    }

    // ── Tools ────────────────────────────────────────────────────────────────

    /// The map: every theory with how much of the library stands on it.
    pub fn theories(&self, all: bool) -> Value {
        let mut rows: Vec<(bool, usize, Value)> = Vec::new();
        for t in &self.ix.theories {
            let models = self.inhabitants(&t.name).len();
            let assumed = self.assumers(&t.name).len();
            let reach: usize = std::iter::once(t.name.clone())
                .chain(self.ancestors(&t.name))
                .map(|a| self.assumers(&a).len())
                .sum();
            let used = self.ix.get(&t.name).map_or(0, |d| d.used_by.len());
            if !all && !t.local && models + assumed == 0 {
                continue;
            }
            rows.push((t.local, assumed + models + used, json!({
                "name": t.name, "ours": t.local, "class": t.class,
                "extends": t.extends, "models": models, "assumed_by": assumed,
                "holds_for_every_model": reach, "used_by": used,
                "doc": first_para(&t.doc)})));
        }
        rows.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
        let hidden = self.ix.theories.len() - rows.len();
        json!({"theories": rows.into_iter().map(|r| r.2).collect::<Vec<_>>(),
               "hidden": if all { 0 } else { hidden },
               "note": "ours first, then mathlib theories the library assumes or instantiates; \
                        all=true adds the rest of the extends-closure"})
    }

    /// One theory: its place in the hierarchy, its models, what holds for all of them.
    pub fn theory_info(&self, name: &str, limit: usize) -> Result<Value> {
        let t = self.theory(name)?;
        let anc = self.ancestors(&t.name);
        let mut models: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        for d in self.inhabitants(&t.name) {
            let mut v = json!({"name": d.name, "args": d.inhabits["args"], "file": d.file, "line": d.line});
            for k in ["source", "target", "from"] {
                if !d.inhabits[k].is_null() {
                    v[k] = d.inhabits[k].clone();
                }
            }
            models.entry(d.inhabits["role"].as_str().unwrap_or("").to_string()).or_default().push(v);
        }
        // results that hold for every model of t: they assume t or something t extends
        let mut holds = Vec::new();
        let mut via: BTreeMap<String, usize> = BTreeMap::new();
        for a in std::iter::once(t.name.clone()).chain(anc.iter().cloned()) {
            for d in self.assumers(&a) {
                *via.entry(a.clone()).or_default() += 1;
                holds.push((d.kind == "theorem", a.clone(), d));
            }
        }
        holds.sort_by(|x, y| y.0.cmp(&x.0).then(x.2.name.cmp(&y.2.name)));
        holds.dedup_by(|x, y| x.2.name == y.2.name);
        // results that hold only for some models: they assume a theory extending t
        let desc = self.descendants(&t.name);
        let special: BTreeMap<String, usize> = desc.iter()
            .map(|c| (c.clone(), self.assumers(c).len()))
            .filter(|(_, n)| *n > 0)
            .collect();
        let decl = self.ix.get(&t.name);
        Ok(json!({
            "name": t.name, "ours": t.local, "class": t.class, "module": t.module,
            "doc": first_para(&t.doc), "fields": t.fields,
            "extends": t.extends, "ancestors": anc, "extended_by": self.children(&t.name),
            "models": models,
            "holds_for_every_model": {
                "count": holds.len(), "via": via,
                "results": holds.iter().take(limit).map(|(_, a, d)| json!({
                    "name": d.name, "kind": d.kind, "type": d.type_short(), "via": a})).collect::<Vec<_>>()},
            "holds_for_some_models": special,
            "used_by": decl.map(|d| d.used_by.clone()).unwrap_or_default(),
            "mentioned_by": self.ix.decls.iter().filter(|d| d.mentions.contains(&t.name)).count(),
        }))
    }

    /// Cheapest path between two nodes, edges usable in either direction. Passing through a
    /// hub (a node with many edges, like `Real`) costs more, so paths go through specific
    /// mathematics rather than "both mention ℝ".
    pub fn connect(&self, a: &str, b: &str, avoid_uses: bool) -> Result<Value> {
        let (a, b) = (self.resolve(a)?, self.resolve(b)?);
        let base = |l: &str| match l {
            "mentions" => 6,
            "assumes" => 4,
            "uses" => 2,
            _ => 1,
        };
        let mut dist: HashMap<String, usize> = HashMap::from([(a.clone(), 0)]);
        let mut prev: HashMap<String, usize> = HashMap::new();
        let mut heap = BinaryHeap::from([Reverse((0usize, a.clone()))]);
        while let Some(Reverse((d, x))) = heap.pop() {
            if x == b {
                break;
            }
            if dist.get(&x).is_some_and(|&e| e < d) {
                continue;
            }
            for &i in self.adj.get(&x).into_iter().flatten() {
                let e = &self.edges[i];
                if avoid_uses && e.label == "uses" {
                    continue;
                }
                let y = if e.from == x { &e.to } else { &e.from };
                let nd = d + base(&e.label) * 10 + self.degree(y) / 4;
                if dist.get(y).is_none_or(|&old| nd < old) {
                    dist.insert(y.clone(), nd);
                    prev.insert(y.clone(), i);
                    heap.push(Reverse((nd, y.clone())));
                }
            }
        }
        if !dist.contains_key(&b) {
            return Ok(json!({"from": a, "to": b, "connected": false}));
        }
        let mut steps = Vec::new();
        let mut cur = b.clone();
        while cur != a {
            let e = &self.edges[prev[&cur]];
            let other = if e.from == cur { e.to.clone() } else { e.from.clone() };
            steps.push(json!({"from": e.from, "edge": e.label, "to": e.to}));
            cur = other;
        }
        steps.reverse();
        let mut nodes = vec![a.clone()];
        for s in &steps {
            let last = nodes.last().unwrap().clone();
            nodes.push(if s["from"] == last.as_str() { s["to"].as_str() } else { s["from"].as_str() }
                .unwrap_or("").to_string());
        }
        let ids: Vec<Value> = nodes.iter().map(|n| json!({"name": n, "kind": self.kind(n)})).collect();
        let edges: Vec<(String, String, String)> = steps.iter()
            .map(|s| (s["from"].as_str().unwrap().into(), s["to"].as_str().unwrap().into(),
                      s["edge"].as_str().unwrap().into()))
            .collect();
        Ok(json!({"from": a, "to": b, "connected": true, "length": steps.len(), "path": ids,
                  "steps": steps, "mermaid": self.mermaid(&nodes, &edges, &[a.clone(), b.clone()])}))
    }

    /// Everything within `depth` edges of a node (at most `per_node` edges followed from any
    /// one node, so hubs do not flood the answer), with a Mermaid picture.
    pub fn neighborhood(&self, name: &str, depth: usize, per_node: usize, labels: &[String]) -> Result<Value> {
        let root = self.resolve(name)?;
        let mut seen: HashSet<String> = HashSet::from([root.clone()]);
        let mut order = vec![root.clone()];
        let mut edges: BTreeSet<(String, String, String)> = BTreeSet::new();
        let mut q = VecDeque::from([(root.clone(), 0usize)]);
        let mut truncated = BTreeMap::new();
        while let Some((x, d)) = q.pop_front() {
            if d == depth {
                continue;
            }
            let mut inc: Vec<usize> = self.adj.get(&x).cloned().unwrap_or_default();
            inc.retain(|&i| labels.is_empty() || labels.contains(&self.edges[i].label));
            // structural edges first, then by how specific the other end is
            inc.sort_by_key(|&i| {
                let e = &self.edges[i];
                let y = if e.from == x { &e.to } else { &e.from };
                (matches!(e.label.as_str(), "uses" | "mentions" | "assumes"), self.degree(y), y.clone())
            });
            if inc.len() > per_node {
                truncated.insert(x.clone(), inc.len());
                inc.truncate(per_node);
            }
            for i in inc {
                let e = &self.edges[i];
                let y = if e.from == x { e.to.clone() } else { e.from.clone() };
                edges.insert((e.from.clone(), e.to.clone(), e.label.clone()));
                if seen.insert(y.clone()) {
                    order.push(y.clone());
                    q.push_back((y, d + 1));
                }
            }
        }
        let edges: Vec<_> = edges.into_iter().collect();
        let nodes: Vec<Value> = order.iter().map(|n| json!({"name": n, "kind": self.kind(n)})).collect();
        Ok(json!({"root": root, "kind": self.kind(&root), "nodes": nodes,
                  "edges": edges.iter().map(|(f, t, l)| json!({"from": f, "edge": l, "to": t})).collect::<Vec<_>>(),
                  "truncated": truncated,
                  "mermaid": self.mermaid(&order, &edges, std::slice::from_ref(&root))}))
    }

    fn mermaid(&self, nodes: &[String], edges: &[(String, String, String)], focus: &[String]) -> String {
        let id: HashMap<&str, String> = nodes.iter().enumerate().map(|(i, n)| (n.as_str(), format!("n{i}"))).collect();
        let mut out = vec!["flowchart LR".to_string()];
        for n in nodes {
            let lab = short(n).replace('"', "'");
            let shape = match self.kind(n) {
                "theory" => format!("{}{{{{\"{lab}\"}}}}", id[n.as_str()]),
                "decl" => format!("{}[\"{lab}\"]", id[n.as_str()]),
                _ => format!("{}([\"{lab}\"])", id[n.as_str()]),
            };
            let class = if focus.contains(n) { "focus" } else {
                match self.kind(n) {
                    "theory" if self.theories[n.as_str()].local => "ours",
                    "theory" => "mathlib",
                    "decl" => "decl",
                    _ => "concept",
                }
            };
            out.push(format!("  {shape}:::{class}"));
        }
        for (f, t, l) in edges {
            if let (Some(a), Some(b)) = (id.get(f.as_str()), id.get(t.as_str())) {
                out.push(format!("  {a} -->|{l}| {b}"));
            }
        }
        out.extend(CLASSDEFS.iter().map(|s| s.to_string()));
        out.join("\n")
    }
}

pub const CLASSDEFS: [&str; 6] = [
    "  classDef ours fill:#d4e4f7,stroke:#2a4f7a",
    "  classDef mathlib fill:#f7ecd4,stroke:#a73",
    "  classDef decl fill:#d4f7d4,stroke:#2a7a2a",
    "  classDef concept fill:#eee,stroke:#999",
    "  classDef focus fill:#f7d4f0,stroke:#93a,stroke-width:2px",
    "  classDef area fill:#fff,stroke:#333,stroke-width:2px",
];

// ── The overview picture ─────────────────────────────────────────────────────

fn mid(i: usize) -> String {
    format!("t{i}")
}

/// Two Mermaid diagrams: the theory map (our theories, the mathlib classes the library
/// assumes, inheritance between them transitively reduced, our constructions and
/// translations), and the area map (which parts of the library build on which; in each
/// area's box, the classes it assumes and the mathlib concepts it mentions most).
pub fn overview(ix: &Index) -> (String, String) {
    let g = Graph::new(ix);
    // theories in the picture: ours, and mathlib's that are assumed or instantiated
    let mut shown: Vec<String> = ix.theories.iter()
        .filter(|t| t.local || !g.assumers(&t.name).is_empty()
            || g.inhabitants(&t.name).iter().any(|d| d.inhabits["role"] == "instance"))
        .map(|t| t.name.clone())
        .collect();
    shown.sort();
    let set: HashSet<&str> = shown.iter().map(String::as_str).collect();
    let anc: HashMap<&str, HashSet<String>> =
        shown.iter().map(|t| (t.as_str(), g.ancestors(t).into_iter().collect())).collect();
    let id: HashMap<&str, String> = shown.iter().enumerate().map(|(i, t)| (t.as_str(), mid(i))).collect();
    let mut a = vec!["flowchart BT".to_string()];
    for t in &shown {
        let th = g.theories[t.as_str()];
        let mut lab = short(t).to_string();
        let n = g.assumers(t).len();
        if n > 0 {
            lab += &format!("<br/><i>assumed by {n}</i>");
        }
        let ops: Vec<String> = g.inhabitants(t).iter().filter(|d| d.inhabits["role"] == "operation")
            .map(|d| d.name.rsplit('.').next().unwrap_or("").to_string()).collect();
        if !ops.is_empty() {
            lab += &format!("<br/><i>ops: {}</i>", ops.join(", "));
        }
        a.push(format!("  {}{{{{\"{lab}\"}}}}:::{}", id[t.as_str()], if th.local { "ours" } else { "mathlib" }));
    }
    // inheritance among the shown theories, transitively reduced
    for t in &shown {
        let up: Vec<&String> = anc[t.as_str()].iter().filter(|p| set.contains(p.as_str())).collect();
        for p in &up {
            let implied = up.iter().any(|q| q != p && anc[q.as_str()].contains(p.as_str()));
            if !implied {
                a.push(format!("  {} -->|extends| {}", id[t.as_str()], id[p.as_str()]));
            }
        }
    }
    // our constructions, translations, instances
    let mut k = 0;
    for d in &ix.decls {
        let (Some(th), Some(role)) = (d.inhabits["theory"].as_str(), d.inhabits["role"].as_str()) else { continue };
        let Some(tid) = id.get(th) else { continue };
        let nm = short(&d.name);
        match role {
            "construction" if ix.theories.iter().any(|t| t.name == th && t.local) => {
                let args = d.inhabits["args"].as_array().map(|v| v.iter().filter_map(|x| x.as_str())
                    .collect::<Vec<_>>().join(" ")).unwrap_or_default();
                if args.contains('→') || args.len() > 30 {
                    continue; // families (functions into the theory), not specific objects
                }
                a.push(format!("  c{k}[\"{nm}<br/><i>{}</i>\"]:::decl", args.replace('"', "'")));
                a.push(format!("  c{k} -->|construction| {tid}"));
                k += 1;
            }
            "translation" => {
                for f in d.inhabits["from"].as_array().into_iter().flatten() {
                    if let Some(fid) = f.as_str().and_then(|f| id.get(f)) {
                        a.push(format!("  {fid} -->|\"{}\"| {tid}", nm.rsplit('.').next().unwrap_or(nm)));
                    }
                }
            }
            "instance" => {
                let on = d.inhabits["args"][0].as_str().unwrap_or("").replace('"', "'");
                a.push(format!("  c{k}([\"{}\"]):::concept", short(&on)));
                a.push(format!("  c{k} -->|instance| {tid}"));
                k += 1;
            }
            _ => {}
        }
    }
    a.extend(CLASSDEFS.iter().map(|s| s.to_string()));

    // the area map: areas, and which build on which; each area's main assumptions and
    // subject matter go in its box (as edges they turn the picture into a hairball)
    let mut areas: BTreeMap<&str, usize> = BTreeMap::new();
    let mut cross: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let mut assumes: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut mentions: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    for d in &ix.decls {
        let x = area(&d.module);
        *areas.entry(x).or_default() += 1;
        for u in &d.uses {
            if let Some(ud) = ix.get(u) {
                let y = area(&ud.module);
                if x != y {
                    *cross.entry((x, y)).or_default() += 1;
                }
            }
        }
        for c in d.assumes.iter().filter_map(|c| c["class"].as_str()) {
            *assumes.entry(x).or_default().entry(c).or_default() += 1;
        }
        for m in &d.mentions {
            *mentions.entry(x).or_default().entry(m.as_str()).or_default() += 1;
        }
    }
    let top = |m: Option<&BTreeMap<&str, usize>>, k: usize| -> String {
        let mut v: Vec<(&&str, &usize)> = m.map(|m| m.iter().collect()).unwrap_or_default();
        v.sort_by(|p, q| q.1.cmp(p.1).then(p.0.cmp(q.0)));
        v.into_iter().take(k).map(|(n, _)| short(n).to_string()).collect::<Vec<_>>().join(", ")
    };
    let aid: HashMap<&str, String> = areas.keys().enumerate().map(|(i, a)| (*a, format!("a{i}"))).collect();
    let mut b = vec!["flowchart BT".to_string()];
    for (ar, n) in &areas {
        let mut lab = format!("<b>{ar}</b> · {n}");
        let asm = top(assumes.get(ar), 3);
        if !asm.is_empty() {
            lab += &format!("<br/><i>for every</i> {asm}");
        }
        lab += &format!("<br/><i>about</i> {}", top(mentions.get(ar), 4));
        b.push(format!("  {}[\"{}\"]:::area", aid[ar], lab.replace('"', "'")));
    }
    for ((x, y), n) in &cross {
        b.push(format!("  {} -->|{n}| {}", aid[x], aid[y]));
    }
    b.extend(CLASSDEFS.iter().map(|s| s.to_string()));
    (a.join("\n"), b.join("\n"))
}
