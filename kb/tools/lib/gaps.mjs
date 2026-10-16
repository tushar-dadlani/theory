// The factory's queue, computed from the web: places where a bridge is missing or weaker than it
// could be. These are targets, not results; nothing here has been attempted.
const RINGLIKE = /^(GaussianInt|ℤ√|ZMod|ℤ_\[|Polynomial|ℂ$|ℚ$|ℤ$|Matrix)/;

export function computeGaps(web) {
  const { ix, bridges, concepts, ladders } = web;
  const gaps = [];
  const reach = (names) => names.reduce((s, n) => s + (ix.usedByCount.get(n) || 0), 0);

  // 1. Concepts with no mathlib anchor at all.
  for (const c of concepts.filter((c) => !c.anchor)) {
    const r = reach(c.members.map((m) => m.name));
    gaps.push({
      id: `anchor-${c.key}`, kind: 'anchor', concept: c.key,
      title: `Anchor ${c.title.toLowerCase()} to mathlib`,
      detail: `${c.members.map((m) => m.short).join(', ')} are used by ${r} declarations, but no bridge reaches a mathlib type.`,
      reach: r,
    });
  }
  // 2. Plain bijections onto ring-like mathlib types: candidates for a ring isomorphism.
  const ringInst = new Set(ix.decls.filter((d) => d.inhabits?.role === 'instance' && /Ring|Field/.test(d.inhabits.theory))
    .map((d) => (d.inhabits.args?.[0] || '').split(' ')[0]));
  for (const b of bridges.filter((b) => b.equiv === 'Equiv' && RINGLIKE.test(b.mathlib))) {
    const ours = (b.coq.match(/TDLean\.[\w.]+/) || [])[0];
    if (!ours) continue;
    const d = b.decls[0];
    gaps.push({
      id: `upgrade-${d.name}`, kind: 'upgrade', concept: b.concepts[0] || null,
      title: `Upgrade ${d.short} to a ring isomorphism`,
      detail: `${d.short} : ${ours.replace('TDLean.', '')} ≃ ${b.mathlib} is a plain bijection${ringInst.has(ours) ? '' : `, and ${ours.split('.').pop()} has no ring instance yet`}.`,
      reach: ix.usedByCount.get(d.name) || 0, decl: d.name,
    });
  }
  // 3. One-way bridges: either find the condition that makes them exact, or record why not.
  for (const b of bridges.filter((b) => b.status === 'one-way')) {
    gaps.push({
      id: `oneway-${b.id}`, kind: 'one-way', concept: b.concepts[0] || null,
      title: `Strengthen a one-way bridge: ${b.decls[0].short}`,
      detail: `${b.coq.replace(/`/g, '')} vs ${b.mathlib.replace(/`/g, '')}. Recorded status: ${b.statusRaw.replace(/`/g, '')}`,
      reach: reach(b.decls.map((d) => d.name)), counterexample: /counterexample/i.test(b.statusRaw),
    });
  }
  // 4. Open rungs on curated ladders.
  for (const [key, l] of Object.entries(ladders)) for (const n of l.nodes.filter((n) => n.trust === 'open')) {
    gaps.push({ id: `ladder-${key}-${n.id}`, kind: 'ladder', concept: key === 'omega' ? 'bilinear-rank-omega' : null, title: n.label, detail: `Open rung on ${l.title.split(':')[0]}; ${l.nodes.filter((m) => m.trust === 'kernel-checked').length} rungs below it are kernel-checked.`, reach: l.nodes.filter((m) => m.trust === 'kernel-checked').length, ladder: key });
  }
  // 5. Bridges that no concept claims: grouped by the mathlib constant they name.
  const loose = bridges.filter((b) => !b.concepts.length);
  const heads = new Map();
  for (const b of loose) {
    const h = (b.mathlib.match(/`([A-Z][\w]*(?:\.[\w]+)?)/) || [])[1] || 'notation';
    heads.set(h, (heads.get(h) || 0) + 1);
  }
  const top = [...heads.entries()].sort((a, b) => b[1] - a[1]).slice(0, 6);
  gaps.push({
    id: 'registry-unclaimed', kind: 'registry', concept: null,
    title: `${loose.length} bridges belong to no concept`,
    detail: `Most common mathlib heads: ${top.map(([h, n]) => `${h} (${n})`).join(', ')}.`,
    reach: loose.length,
  });

  // Priority: ladder work and anchors first (they open the most), then by reach; counterexamples last.
  const W = { ladder: 4, anchor: 3, upgrade: 2, 'one-way': 1, registry: 1.5 };
  for (const g of gaps) g.priority = Math.round(W[g.kind] * Math.log2(2 + g.reach) * (g.counterexample ? 0.3 : 1) * 10) / 10;
  return gaps.sort((a, b) => b.priority - a.priority);
}
