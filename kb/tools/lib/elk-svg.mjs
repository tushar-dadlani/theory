// Layered DAG layout (elkjs, headless) → a self-contained SVG string.
// Used for ladders and bridge paths in both the KB and the (script-free) newsletter.
// Colours come from CSS custom properties with literal fallbacks, so the same SVG follows the
// KB's light/dark theme and still renders in mail clients that ignore custom properties.
import ELK from 'elkjs/lib/elk.bundled.js';

const elk = new ELK();
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

// Rough text widths (px) for layout: 7.2 px/char at 12px mono, 6.4 at 12px sans.
const monoW = (s, px = 11) => s.length * px * 0.6;
const sansW = (s, px = 12) => [...s].length * px * 0.53;

function wrap(s, max) {
  const words = String(s).split(/\s+/);
  const lines = [];
  let cur = '';
  for (const w of words) {
    if ((cur + ' ' + w).trim().length > max && cur) { lines.push(cur); cur = w; } else cur = (cur + ' ' + w).trim();
  }
  if (cur) lines.push(cur);
  return lines;
}

const TRUST = {
  'kernel-checked': { icon: '✓', label: 'kernel-checked', color: 'var(--good, #0ca30c)' },
  sorry: { icon: '✕', label: 'sorry', color: 'var(--critical, #d03b3b)' },
  'extra-axioms': { icon: '!', label: 'extra axioms', color: 'var(--warning, #fab219)' },
  evidence: { icon: '≈', label: 'evidence', color: 'var(--serious, #ec835a)' },
  open: { icon: '○', label: 'open', color: 'var(--text-muted, #8a8984)' },
  mathlib: { icon: '◆', label: 'mathlib', color: 'var(--series-2, #eb6834)' },
  missing: { icon: '?', label: 'missing', color: 'var(--critical, #d03b3b)' },
};

/**
 * nodes: [{id, title, sub?, trust, highlight?, href?}]   edges: [[from, to, kind?]]  (kind: 'open'|'cond'|'one-way')
 * opts: {direction: 'UP'|'RIGHT', maxWidth, wrapAt}
 */
export async function dagSvg(nodes, edges, opts = {}) {
  const wrapAt = opts.wrapAt ?? 30;
  const prepared = nodes.map((n) => {
    const titleLines = wrap(n.title, wrapAt);
    const subLines = n.sub ? wrap(n.sub, Math.round(wrapAt * 1.15)) : [];
    const w = Math.max(...titleLines.map((l) => sansW(l, 12)), ...subLines.map((l) => monoW(l, 10)), 60) + 34;
    const h = 14 + titleLines.length * 15 + subLines.length * 13;
    return { ...n, titleLines, subLines, width: Math.ceil(w), height: h };
  });
  const graph = {
    id: 'root',
    layoutOptions: {
      'elk.algorithm': 'layered',
      'elk.direction': opts.direction || 'UP',
      'elk.layered.spacing.nodeNodeBetweenLayers': '34',
      'elk.spacing.nodeNode': '18',
      'elk.edgeRouting': 'SPLINES',
      'elk.layered.nodePlacement.strategy': 'NETWORK_SIMPLEX',
    },
    children: prepared.map((n) => ({ id: n.id, width: n.width, height: n.height })),
    edges: edges.map(([s, t], i) => ({ id: 'e' + i, sources: [s], targets: [t] })),
  };
  const out = await elk.layout(graph);
  const pad = 8;
  const W = Math.ceil(out.width + pad * 2), H = Math.ceil(out.height + pad * 2);
  const byId = new Map(prepared.map((n) => [n.id, n]));
  const parts = [];
  parts.push(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="${esc(opts.label || 'dependency graph')}" class="dag" style="max-width:100%;height:auto;font-family:Inter,system-ui,sans-serif">`);
  parts.push(`<defs><marker id="arr${opts.idSuffix || ''}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0.5 L7.5,4 L0,7.5 z" fill="var(--text-muted, #8a8984)"/></marker></defs>`);
  out.edges.forEach((e, i) => {
    const kind = edges[i][2];
    for (const sec of e.sections || []) {
      const pts = [sec.startPoint, ...(sec.bendPoints || []), sec.endPoint];
      let d = `M${pts[0].x + pad},${pts[0].y + pad}`;
      if (pts.length === 2) d += ` L${pts[1].x + pad},${pts[1].y + pad}`;
      else for (let k = 1; k < pts.length; k += 3) {
        const [a, b, c] = [pts[k], pts[k + 1] || pts[pts.length - 1], pts[k + 2] || pts[pts.length - 1]];
        d += ` C${a.x + pad},${a.y + pad} ${b.x + pad},${b.y + pad} ${c.x + pad},${c.y + pad}`;
      }
      const dash = kind === 'open' ? ' stroke-dasharray="4 3"' : kind === 'cond' ? ' stroke-dasharray="6 3"' : kind === 'one-way' ? ' stroke-dasharray="1.5 3"' : '';
      parts.push(`<path d="${d}" fill="none" stroke="var(--text-muted, #8a8984)" stroke-width="1.5"${dash} marker-end="url(#arr${opts.idSuffix || ''})"/>`);
    }
  });
  for (const c of out.children) {
    const n = byId.get(c.id);
    const t = TRUST[n.trust] || TRUST.missing;
    const x = c.x + pad, y = c.y + pad;
    const open = n.trust === 'open';
    const stroke = n.highlight ? 'var(--series-1, #2a78d6)' : 'var(--border, #d9d8d4)';
    const g = [];
    g.push(`<rect x="${x}" y="${y}" width="${c.width}" height="${c.height}" rx="6" fill="${open ? 'none' : 'var(--surface-2, #ffffff)'}" stroke="${stroke}" stroke-width="${n.highlight ? 2 : 1}"${open ? ' stroke-dasharray="4 3"' : ''}/>`);
    g.push(`<text x="${x + 10}" y="${y + 19}" font-size="12" fill="${t.color}" aria-label="${esc(t.label)}">${t.icon}</text>`);
    n.titleLines.forEach((l, k) => g.push(`<text x="${x + 24}" y="${y + 19 + k * 15}" font-size="12" font-weight="600" fill="var(--text-primary, #0b0b0b)">${esc(l)}</text>`));
    n.subLines.forEach((l, k) => g.push(`<text x="${x + 24}" y="${y + 19 + n.titleLines.length * 15 + k * 13}" font-size="10" font-family="'JetBrains Mono',ui-monospace,monospace" fill="var(--text-secondary, #52514e)">${esc(l)}</text>`));
    const title = `<title>${esc(n.title)}${n.sub ? ' — ' + esc(n.sub) : ''} (${t.label})</title>`;
    parts.push(n.href ? `<a href="${esc(n.href)}">${title}${g.join('')}</a>` : `<g>${title}${g.join('')}</g>`);
  }
  parts.push('</svg>');
  return parts.join('');
}
