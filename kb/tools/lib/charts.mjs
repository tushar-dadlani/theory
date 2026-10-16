// Observable Plot rendered server-side (jsdom) to static SVG, shared by the KB and the newsletter.
// Bridge status is ordinal (exact > cond > one-way), so it is encoded on one hue, dark → light,
// plus a dash pattern on lines; colour never carries it alone (every series is direct-labelled).
// Each mark carries a <title>, so hovering shows a native tooltip without any script.
import * as Plot from '@observablehq/plot';
import { JSDOM } from 'jsdom';

const { document } = new JSDOM('').window;

export const STATUS = ['exact', 'cond', 'one-way'];
// Sequential blue (reference palette), stepped for each surface.
export const STATUS_COLOR = {
  light: { exact: '#184f95', cond: '#3987e5', 'one-way': '#86b6ef' },
  dark: { exact: '#9ec5f4', cond: '#3987e5', 'one-way': '#1c5cab' },
};
const DASH = { exact: null, cond: '6 3', 'one-way': '1.5 3' };
const INK = {
  light: { text: '#52514e', grid: '#e1e0d9', surface: '#fcfcfb' },
  dark: { text: '#c3c2b7', grid: '#2c2c2a', surface: '#1a1a19' },
};

const style = (mode) => ({
  fontFamily: 'Inter, system-ui, sans-serif', fontSize: '11px', color: INK[mode].text,
  background: 'transparent', overflow: 'visible',
});

function serialize(el) {
  // Plot emits a <figure> when there is a legend/title; we only ever ask for the bare <svg>.
  const svg = el.tagName.toLowerCase() === 'svg' ? el : el.querySelector('svg');
  svg.setAttribute('role', 'img');
  return svg.outerHTML;
}

/** Cumulative bridges by porting wave, one line per status. rows: bridges with {wave, status}. */
export function growthChart(bridges, { mode = 'light', width = 560, height = 220, highlightWave } = {}) {
  const waves = [...new Set(bridges.map((b) => b.wave).filter(Boolean))].sort((a, b) => a - b);
  const data = [];
  for (const s of STATUS) {
    let acc = 0;
    for (const w of waves) {
      acc += bridges.filter((b) => b.wave === w && b.status === s).length;
      data.push({ wave: w, status: s, total: acc });
    }
  }
  const last = waves[waves.length - 1];
  const ends = data.filter((d) => d.wave === last);
  const marks = [
    Plot.gridY({ stroke: INK[mode].grid, strokeOpacity: 1 }),
    Plot.ruleY([0], { stroke: INK[mode].text, strokeOpacity: 0.5 }),
    ...STATUS.map((s) => Plot.line(data.filter((d) => d.status === s), {
      x: 'wave', y: 'total', stroke: STATUS_COLOR[mode][s], strokeWidth: 2, strokeDasharray: DASH[s], curve: 'monotone-x',
    })),
    Plot.dot(data, {
      x: 'wave', y: 'total', r: 6, fill: 'transparent', stroke: 'transparent',
      title: (d) => `Wave ${d.wave} · ${d.status}: ${d.total} bridges so far`,
    }),
    Plot.dot(ends, { x: 'wave', y: 'total', r: 3, fill: (d) => STATUS_COLOR[mode][d.status], stroke: INK[mode].surface, strokeWidth: 2 }),
    Plot.text(ends, { x: 'wave', y: 'total', text: (d) => `${d.status} ${d.total}`, dx: 8, textAnchor: 'start', fill: INK[mode].text, fontWeight: 600 }),
  ];
  if (highlightWave) marks.unshift(Plot.ruleX([highlightWave], { stroke: INK[mode].grid, strokeWidth: 10 }));
  return serialize(Plot.plot({
    document, width, height, marginRight: 84, marginLeft: 36, marginBottom: 30, style: style(mode),
    x: { label: 'porting wave →', labelAnchor: 'right', tickFormat: 'd', ticks: 8 },
    y: { label: '↑ bridges (cumulative)', grid: false, ticks: 5 },
    marks,
  }));
}

/** Bridges per concept, stacked by status, sorted. concepts: [{title, byStatus}] */
export function conceptBars(concepts, { mode = 'light', width = 560 } = {}) {
  const order = [...concepts].sort((a, b) => b.count - a.count).map((c) => c.title);
  const data = concepts.flatMap((c) => STATUS.map((s) => ({ concept: c.title, status: s, n: c.byStatus[s] })));
  return serialize(Plot.plot({
    document, width, height: 26 * order.length + 40, marginLeft: 200, marginRight: 40, style: style(mode),
    x: { label: 'bridges →', labelAnchor: 'right', grid: true, ticks: 5 },
    y: { label: null, domain: order },
    color: { domain: STATUS, range: STATUS.map((s) => STATUS_COLOR[mode][s]) },
    marks: [
      Plot.gridX({ stroke: INK[mode].grid, strokeOpacity: 1 }),
      Plot.barX(data, Plot.stackX({
        x: 'n', y: 'concept', fill: 'status', order: STATUS, insetTop: 4, insetBottom: 4,
        stroke: INK[mode].surface, strokeWidth: 2,
        title: (d) => `${d.concept} · ${d.status}: ${d.n}`,
      })),
      Plot.text(concepts, { x: (c) => c.count, y: 'title', text: (c) => String(c.count), dx: 6, textAnchor: 'start', fill: INK[mode].text }),
      Plot.ruleX([0], { stroke: INK[mode].text, strokeOpacity: 0.5 }),
    ],
  }));
}

/** The status legend, as HTML (shared). */
export function statusLegend(mode = 'light') {
  const sw = (s) => `<svg width="22" height="10" aria-hidden="true"><line x1="1" y1="5" x2="21" y2="5" stroke="${STATUS_COLOR[mode][s]}" stroke-width="2.5"${DASH[s] ? ` stroke-dasharray="${DASH[s]}"` : ''}/></svg>`;
  return `<span class="legend">${STATUS.map((s) => `<span class="legend-item">${sw(s)} ${s}</span>`).join('')}</span>`;
}
