// The concept web, computed from sources only:
//   mcp/index.json            declarations, trust, uses, equivalence roles (the Lean kernel's view)
//   Spectral/DICTIONARY.md    Rocq→mathlib bridge rows with their exact/cond/one-way status
//   kb/concepts.json          curated concept labels (no edges)
//   mcp/ladders.json          curated headline chains
// Nothing here asserts a proof: every bridge carries the trust label of its Lean declarations.
import fs from 'node:fs';
import path from 'node:path';
import { parseDictionary } from './dictionary.mjs';

export function loadIndex(root) {
  const ix = JSON.parse(fs.readFileSync(path.join(root, 'mcp/index.json'), 'utf8'));
  const byName = new Map(ix.decls.map((d) => [d.name, d]));
  const bySuffix = new Map();
  for (const d of ix.decls) {
    const parts = d.name.split('.');
    for (let k = 1; k <= 3 && k < parts.length; k++) {
      const s = parts.slice(-k).join('.');
      if (!bySuffix.has(s)) bySuffix.set(s, []);
      bySuffix.get(s).push(d);
    }
  }
  const usedByCount = new Map();
  for (const d of ix.decls) for (const u of d.uses || []) usedByCount.set(u, (usedByCount.get(u) || 0) + 1);
  return { ...ix, byName, bySuffix, usedByCount, mtime: fs.statSync(path.join(root, 'mcp/index.json')).mtime };
}

// Resolve a name as written in DICTIONARY.md (`CoqReals.Un_cv_iff`, or a bare name continuing
// the previous one's namespace) to an index declaration.
function resolver(ix) {
  return (names) => {
    const out = [];
    let ns = null;
    for (const n of names) {
      if (n.length < 3 && !n.includes('.')) continue;
      let d = ix.byName.get('TDLean.Spectral.' + n) || ix.byName.get('TDLean.' + n);
      if (!d && ns) d = ix.byName.get(ns + '.' + n);
      if (!d) {
        const c = ix.bySuffix.get(n);
        if (c && c.length === 1) d = c[0];
      }
      if (d && (d.kind === 'theorem' || d.kind === 'def' || d.kind === 'abbrev' || d.kind === 'instance')) {
        if (!out.includes(d)) out.push(d);
        ns = d.name.split('.').slice(0, -1).join('.');
      }
    }
    return out;
  };
}

const declView = (d) => ({
  name: d.name, short: d.name.replace(/^TDLean\./, ''), kind: d.kind, trust: d.trust,
  file: d.file, line: d.line, type: d.type, doc: d.doc, axioms: [...(d.axioms || [])].sort(),
});

// Worst trust wins: a bridge is only as trusted as its weakest declaration.
const TRUST_ORDER = ['kernel-checked', 'evidence', 'extra-axioms', 'sorry', 'error'];
const worstTrust = (ds) => ds.map((d) => d.trust).sort((a, b) => TRUST_ORDER.indexOf(b) - TRUST_ORDER.indexOf(a))[0] || 'error';

export function computeWeb(root) {
  const ix = loadIndex(root);
  const registry = JSON.parse(fs.readFileSync(path.join(root, 'kb/concepts.json'), 'utf8')).concepts;
  const ladders = JSON.parse(fs.readFileSync(path.join(root, 'mcp/ladders.json'), 'utf8'));
  const rows = parseDictionary(path.join(root, 'lean/TDLean/Spectral/DICTIONARY.md'));
  const resolve = resolver(ix);
  const matchers = registry.map((c) => ({ key: c.key, re: new RegExp(c.match) }));
  const conceptsOf = (text) => matchers.filter((m) => m.re.test(text)).map((m) => m.key);

  const bridges = [];
  const seen = new Set();
  rows.forEach((r) => {
    const ds = resolve(r.names);
    if (!ds.length) return;
    ds.forEach((d) => seen.add(d.name));
    bridges.push({
      id: `dict-${r.line}`, source: 'dictionary', wave: r.wave, section: r.section,
      status: r.status, statusRaw: r.statusRaw, coq: r.coq, mathlib: r.mathlib,
      decls: ds.map(declView), trust: worstTrust(ds),
      // The mathlib side names the concept; failing that, the section and the bridge's own names.
      concepts: (() => { const k = conceptsOf(r.mathlib); return k.length ? k : conceptsOf(`${r.section} ${r.bridgeText} ${r.coq}`); })(),
      dictLine: r.line,
    });
  });
  // Bundled equivalences between one of our types and a mathlib type (the exporter's `equiv` role).
  for (const d of ix.decls) {
    const h = d.inhabits;
    if (!h || h.role !== 'equiv' || seen.has(d.name)) continue;
    const ours = (s) => /TDLean\./.test(s || '');
    if (ours(h.source) === ours(h.target)) continue;
    bridges.push({
      id: `equiv-${d.name}`, source: 'equiv', wave: null, section: h.theory,
      status: 'exact', statusRaw: `${h.theory}: ${h.source} ≃ ${h.target}`,
      coq: h.source, mathlib: h.target, decls: [declView(d)], trust: d.trust,
      concepts: conceptsOf(`${h.source} ${h.target} ${d.name}`), equiv: h.theory,
    });
  }

  // Bridges a concept names explicitly (a theorem identifying our construction with a mathlib
  // operation that no dictionary row records, such as Brent ⇒ Matrix multiplication).
  for (const c of registry) for (const e of c.bridges || []) {
    const d = ix.byName.get(e.decl);
    if (!d || seen.has(d.name)) continue;
    seen.add(d.name);
    bridges.push({
      id: `named-${d.name}`, source: 'registry', wave: null, section: c.title,
      status: e.status, statusRaw: e.note || e.status, coq: e.ours, mathlib: e.mathlib,
      decls: [declView(d)], trust: d.trust, concepts: [c.key],
    });
  }

  // Concepts with their members, bridges and the results their bridges reach.
  const concepts = registry.map((c) => {
    const bs = bridges.filter((b) => b.concepts.includes(c.key));
    const byStatus = { exact: 0, cond: 0, 'one-way': 0 };
    bs.forEach((b) => byStatus[b.status]++);
    const members = c.members.map((n) => ix.byName.get(n)).filter(Boolean).map((d) => ({
      ...declView(d),
      usedBy: ix.usedByCount.get(d.name) || 0,
    }));
    const bridgeNames = new Set(bs.flatMap((b) => b.decls.map((d) => d.name)));
    const reach = new Map();
    for (const n of bridgeNames) for (const u of ix.byName.get(n)?.used_by || []) {
      if (bridgeNames.has(u)) continue;
      const d = ix.byName.get(u);
      if (d && d.kind === 'theorem') reach.set(u, (reach.get(u) || 0) + 1);
    }
    const reached = [...reach.entries()]
      .map(([n, k]) => ({ ...declView(ix.byName.get(n)), via: k, usedBy: (ix.byName.get(n).used_by || []).length }))
      .sort((a, b) => b.via - a.via || b.usedBy - a.usedBy);
    const anchoredBy = bs.filter((b) => b.equiv && b.status === 'exact');
    return {
      ...c, bridges: bs.map((b) => b.id), count: bs.length, byStatus,
      members, reached: reached.slice(0, 10), reachCount: reached.length,
      anchored: c.anchor ? anchoredBy.length > 0 || byStatus.exact > 0 : false,
      waves: [...new Set(bs.map((b) => b.wave).filter(Boolean))].sort((a, b) => a - b),
    };
  });

  // Concept-to-concept links: a declaration in one concept's bridges uses one in another's.
  const owner = new Map();
  bridges.forEach((b) => b.decls.forEach((d) => {
    if (!owner.has(d.name)) owner.set(d.name, new Set());
    b.concepts.forEach((k) => owner.get(d.name).add(k));
  }));
  const linkW = new Map();
  for (const [n, ks] of owner) for (const u of ix.byName.get(n)?.uses || []) {
    const ks2 = owner.get(u);
    if (!ks2) continue;
    for (const a of ks) for (const b of ks2) if (a !== b) {
      const key = [a, b].sort().join('|');
      linkW.set(key, (linkW.get(key) || 0) + 1);
    }
  }
  // Shared bridges also link concepts (one bridge identifying ζ through a series, say).
  bridges.forEach((b) => {
    for (let i = 0; i < b.concepts.length; i++) for (let j = i + 1; j < b.concepts.length; j++) {
      const key = [b.concepts[i], b.concepts[j]].sort().join('|');
      linkW.set(key, (linkW.get(key) || 0) + 1);
    }
  });
  const links = [...linkW.entries()].map(([k, w]) => ({ a: k.split('|')[0], b: k.split('|')[1], weight: w }));

  return { ix, bridges, concepts, links, ladders: Object.fromEntries(Object.entries(ladders).map(([k, l]) => [k, ladderGraph(ix, l)])), rows };
}

// A ladder as the transitively reduced `uses` graph between its rungs (what `ladder(key)` returns).
export function ladderGraph(ix, l) {
  const rungs = Object.keys(l.nodes);
  const set = new Set(rungs);
  const reach = new Map();
  for (const r of rungs) {
    // Rungs reachable from r through non-rung intermediates.
    const out = new Set(), stack = [...(ix.byName.get(r)?.uses || [])], vis = new Set();
    while (stack.length) {
      const u = stack.pop();
      if (vis.has(u)) continue;
      vis.add(u);
      if (set.has(u)) { out.add(u); continue; }
      for (const v of ix.byName.get(u)?.uses || []) stack.push(v);
    }
    reach.set(r, out);
  }
  // Transitive reduction over the rung DAG.
  const closure = (r, memo = new Map()) => {
    if (memo.has(r)) return memo.get(r);
    const s = new Set();
    for (const u of reach.get(r)) { s.add(u); for (const v of closure(u, memo)) s.add(v); }
    memo.set(r, s);
    return s;
  };
  const memo = new Map();
  const edges = [];
  for (const r of rungs) for (const u of reach.get(r)) {
    const redundant = [...reach.get(r)].some((w) => w !== u && closure(w, memo).has(u));
    if (!redundant) edges.push([u, r]);
  }
  const open = Object.entries(l.open || {}).map(([name, deps]) => ({ name, deps }));
  for (const o of open) for (const dep of o.deps) edges.push([dep, o.name, 'open']);
  return {
    title: l.title,
    nodes: [
      ...rungs.map((r) => ({ id: r, label: l.nodes[r], short: r.replace(/^TDLean\./, ''), trust: ix.byName.get(r)?.trust || 'missing' })),
      ...open.map((o) => ({ id: o.name, label: o.name, short: '', trust: 'open' })),
    ],
    edges,
  };
}

export function snapshot(web, date) {
  const s = { exact: 0, cond: 0, 'one-way': 0 };
  web.bridges.forEach((b) => s[b.status]++);
  const ours = web.ix.theories.filter((t) => t.local && !t.class);
  const anchoredTypes = new Set(web.bridges.filter((b) => b.equiv).map((b) => b.coq.match(/TDLean\.[\w.]+/)?.[0]).filter(Boolean));
  const ladderRungs = Object.values(web.ladders).flatMap((l) => l.nodes);
  return {
    date,
    index_built: web.ix.mtime.toISOString(),
    concepts: web.concepts.length,
    bridges: web.bridges.length,
    by_status: s,
    by_trust: web.bridges.reduce((m, b) => ((m[b.trust] = (m[b.trust] || 0) + 1), m), {}),
    structures_ours: ours.length,
    structures_anchored: ours.filter((t) => anchoredTypes.has(t.name)).length,
    rungs_closed: ladderRungs.filter((n) => n.trust === 'kernel-checked').length,
    rungs_open: ladderRungs.filter((n) => n.trust === 'open').length,
    latest_wave: Math.max(...web.bridges.map((b) => b.wave || 0)),
    per_concept: Object.fromEntries(web.concepts.map((c) => [c.key, c.count])),
  };
}
