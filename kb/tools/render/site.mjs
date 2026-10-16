// The knowledge base site. Reads the render model (lib/model.mjs); decides nothing about content.
// Every declaration it mentions gets a page under decl/, so no link leaves the site.
import fs from 'node:fs';
import path from 'node:path';
import { dagSvg } from '../lib/elk-svg.mjs';
import { growthChart, conceptBars, statusLegend, STATUS } from '../lib/charts.mjs';
import { lean, tex, esc, inlineMd, paraMd, trustBadge, statusBadge } from '../lib/render.mjs';
import { termPatterns, linkTerms } from '../lib/glossary-link.mjs';
import { lessonBody, lessonAnswer } from './lesson.mjs';

const fmtDate = (d) => new Date(d + 'T12:00:00Z').toLocaleDateString('en-GB', { day: 'numeric', month: 'long', year: 'numeric' });
const fmtDay = (d) => new Date(d + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' });
const fmtShort = (d) => new Date(d + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'short', day: 'numeric', month: 'short', timeZone: 'UTC' });
const nf = (n) => Number(n).toLocaleString('en-US');
const short = (n) => n.replace(/^TDLean\./, '');
const last = (n) => n.split('.').pop();
export const declSlug = (n) => n.replace(/[^A-Za-z0-9._-]/g, (c) => `_${c.codePointAt(0).toString(16)}_`);
const stripOracle = (doc) => (doc || '').replace(/^ORACLE[^:]*:\s*\S+\.v\s*:\s*[^.]*\.\s*/, '').trim();
const oracleOf = (doc) => (doc || '').match(/^ORACLE[^:]*:\s*(\S+\.v)\s*:\s*([^.\s]+)/)?.slice(1, 3).join(' : ') || null;

export async function renderSite(model, { outDir, write, search = true }) {
  const { web, ix, snap, gaps, discoveries, attempts, editorial, conceptByKey, bridgeById, reachOf, usedBy, date } = model;

  // ── Declaration pages: the set is whatever the other pages mention, plus one hop around it ──
  const wanted = new Set();
  const declHref = (name, depth) => { wanted.add(name); return `${'../'.repeat(depth)}decl/${declSlug(name)}.html`; };
  const declChip = (d, depth, label) => {
    const ok = d.trust === 'kernel-checked';
    return `<a class="decl" href="${declHref(d.name, depth)}" title="${esc(d.name)} · ${esc(d.trust)}"><span class="${ok ? 'ok' : 'bad'}" aria-label="${esc(d.trust)}">${ok ? '✓' : '✕'}</span>${esc(label ?? short(d.name))}</a>`;
  };
  const issueHref = (id, depth) => `${'../'.repeat(depth)}issues/${model.lessonNumber(id)}.html`;
  const conceptLink = (k, depth) => { const c = conceptByKey.get(k); return c ? `<a href="${'../'.repeat(depth)}concepts/${k}.html">${esc(c.title)}</a>` : esc(k); };
  const bothModes = (fn) => `<div class="chart-light">${fn('light')}</div><div class="chart-dark">${fn('dark')}</div>`;
  const statusBar = (c) => `<div class="bar" role="img" aria-label="${STATUS.map((s) => `${c.byStatus[s]} ${s}`).join(', ')}">${STATUS.map((s) => (c.byStatus[s] ? `<i class="${s}" style="flex:${c.byStatus[s]}"></i>` : '')).join('')}</div>`;

  const NAV = [['index.html', 'Today'], ['issues/index.html', 'All issues'], ['glossary/index.html', 'Words'], ['web.html', 'The library'], ['concepts/index.html', 'Concepts'], ['discoveries/index.html', 'Discoveries'], ['ladders.html', 'Ladders']];
  const NAV_MAIN = NAV.slice(0, 6);
  function page({ title, active, depth = 0, body, head = '', scripts = '', description = '' }) {
    const up = '../'.repeat(depth);
    return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · 10 min math</title>${description ? `<meta name="description" content="${esc(description)}">` : ''}
<script>try{const t=localStorage.getItem('kb-theme');if(t)document.documentElement.dataset.theme=t}catch(e){}</script>
<link rel="stylesheet" href="${up}assets/katex/katex.min.css"><link rel="stylesheet" href="${up}assets/kb.css">${head}
</head><body>
<header class="rmast"><div class="rbar"><span>${fmtDay(date)}</span><span class="spacer"></span><a class="icon-btn" href="${up}search.html">Search</a><button class="icon-btn" type="button" onclick="kbTheme()" aria-label="Toggle light or dark theme">Light / dark</button></div>
<a class="nameplate" href="${up}index.html">10 min <em>math</em></a>
<div class="tagline">A small piece of mathematics every day, checked by a computer</div>
</header>
<main data-pagefind-body>${body}</main>
<footer class="site-foot"><div class="site-foot-in">10 min <em>math</em> · every theorem checked by the Lean kernel</div></footer>
<script>function kbTheme(){const r=document.documentElement;const dark=r.dataset.theme?r.dataset.theme==='dark':matchMedia('(prefers-color-scheme: dark)').matches;r.dataset.theme=dark?'light':'dark';try{localStorage.setItem('kb-theme',r.dataset.theme)}catch(e){}document.dispatchEvent(new Event('kb-theme'))}</script>
${scripts}</body></html>`;
  }
  const sectionHead = (title, aside = '') => `<div class="section-head"><h2>${title}</h2>${aside ? `<span class="aside">${aside}</span>` : ''}</div>`;
  const discRow = (r, depth) => `<div class="row"><a class="t" href="${'../'.repeat(depth)}discoveries/${r.slug}.html">${esc(r.title)}</a><span class="date">${fmtDate(r.date)}</span>
<div class="m"><span class="badge kind">${esc(r.kind)}</span>${r.status ? statusBadge(r.status) : ''}${trustBadge(r.trust)}<span>${(r.concepts || []).map((k) => conceptLink(k, depth)).join(' · ')}</span></div></div>`;
  const gapRow = (g, depth) => `<div class="row"><span class="t">${esc(g.title)}</span><span class="badge kind">${esc(g.kind)}</span><div class="d">${esc(g.detail)}</div>${g.concept ? `<div class="m">${conceptLink(g.concept, depth)}</div>` : ''}</div>`;

  // ── Home: today's lesson first; the library behind the course below ──
  const exactPct = Math.round((100 * snap.by_status.exact) / snap.bridges);
  const anchored = web.concepts.filter((c) => c.anchored).length;
  const { season, schedule } = model;
  const TL = model.todayLesson;
  const firstSentences = (t, n = 2) => String(t).split(/(?<=[.!?])\s+/).slice(0, n).join(' ');
  const upcoming = season.order.filter((l) => (schedule.lessons[l.id]?.date || '') >= date).slice(0, 6);
  const issueNo = (id) => `No. ${model.lessonNumber(id)}`;
  const tocLine = (l, depth, { question = false } = {}) => { const e = schedule.lessons[l.id] || {}; const pub = e.status === 'published' && e.date <= date;
    const inner = `<span class="no">${issueNo(l.id)}</span><span class="tt">${esc(l.title)}</span><span class="dots"></span><span class="dt">${e.date === date ? 'Today' : fmtShort(e.date)}</span>`;
    return `<li class="${e.date === date ? 'today' : pub ? '' : 'later'}">${pub ? `<a class="tl" href="${issueHref(l.id, depth)}">${inner}</a>` : `<span class="tl">${inner}</span>`}${question ? `<div class="q">${esc(l.question)}</div>` : ''}</li>`; };
  // ── One issue, in full (front page stream and permalink page) ──
  const issueHtml = (L, depth, { permalink = true } = {}) => {
    const up = '../'.repeat(depth);
    const known = new Map([...model.glossary].filter(([, e]) => e.date < L.date || (L.terms || []).some((t) => t.key === e.key)));
    const used = new Set((L.terms || []).map((t) => t.key));
    const G = (t) => linkTerms(t || '', termPatterns(known, model.curriculumByKey), (k) => `${up}glossary/${k}.html`, used);
    const i = season.order.findIndex((l) => l.id === L.id);
    const unit = season.units.find((u) => u.id === L.entry.unit).title;
    const title = permalink ? `<a href="${issueHref(L.id, depth)}">${esc(L.title)}</a>` : esc(L.title);
    return `<article class="chapter" id="${L.id}">
<header class="ch-head"><div class="ch-no">${i + 1}</div><div class="kicker">No. ${i + 1} · ${fmtDay(L.date)} · ${esc(unit)}</div>
<h1 class="l-title">${title}</h1><p class="l-question">${esc(L.question)}</p><hr class="ch-rule"></header>
${lessonBody(L, { G, chip: (n) => declChip(ix.byName.get(n), depth), lean, number: i + 1, dateLabel: fmtDay(L.date), unitTitle: '', showHead: false, objectives: L.entry.objectives || [], aliases: (k) => model.curriculumByKey.get(k)?.aliases || [], answers: `<details class="l-reveal"><summary>Show the answers</summary>${lessonAnswer(L, G, lean)}</details>` })}
<div class="colophon">
<div><dl><dt>Issue</dt><dd>No. ${i + 1} · ${fmtDay(L.date)}</dd></dl></div>
<div><dl><dt>Theorems</dt><dd><div class="decls">${L.entry.anchors.map((n) => declChip(ix.byName.get(n), depth, last(n))).join('')}</div></dd></dl></div>
${L.entry.builds_on.length ? `<div><dl><dt>Read first</dt><dd>${L.entry.builds_on.map((b) => `<a href="${issueHref(b, depth)}">${esc(season.byId.get(b).title)}</a>`).join(', ')}</dd></dl></div>` : ''}
<div><dl><dt>Written by</dt><dd class="small">${esc(L.writer || 'writer')}; checked before publication</dd></dl></div>
</div>
</article>`;
  };

  // ── The front page: every published issue, newest first, one continuous scroll ──
  const stream = model.lessons.slice().reverse();
  write('index.html', page({
    title: '10 min math', active: 'Today', description: 'A small piece of mathematics every day, about ten minutes, built on a library a computer has checked.', body: `
${stream.length ? stream.map((L) => issueHtml(L, 0)).join('\n<div class="issue-sep" aria-hidden="true">❦</div>\n') : '<p class="dek centered">The first issue is on its way.</p>'}
${stream.length ? `<p class="stream-end">That is every issue so far. A new one arrives each day.</p>` : ''}`,
  }));

  write('search.html', page({
    title: 'Search', depth: 0, body: `<div class="kicker">Search</div><h1 class="title">Search the knowledge base</h1><p class="dek">Concepts, discoveries, ladders and every declaration page.</p><div class="searchbox" id="search"></div>`,
    head: search ? '<link rel="stylesheet" href="pagefind/pagefind-ui.css">' : '',
    scripts: search ? `<script src="pagefind/pagefind-ui.js"></script><script>new PagefindUI({element:'#search',showSubResults:true,showImages:false,autofocus:true})</script>` : '',
  }));

  // ── Concepts ──
  const discByConcept = (k) => discoveries.filter((r) => (r.concepts || []).includes(k));
  for (const c of web.concepts) {
    const bs = c.bridges.map((id) => bridgeById.get(id));
    const featured = [...bs].sort((a, b) => (b.equiv ? 1 : 0) - (a.equiv ? 1 : 0) || reachOf(b) - reachOf(a)).slice(0, 8);
    let graph = '';
    if (featured.length) {
      const nodes = [], edges = [];
      featured.forEach((b, i) => {
        const d = b.decls[0];
        nodes.push({ id: `o${i}`, title: (b.coq || '').replace(/`/g, '').replace(/^TDLean\./, '').slice(0, 60) || short(d.name), sub: short(d.name).split('.').slice(-2).join('.'), trust: b.trust, href: declHref(d.name, 1) });
        nodes.push({ id: `m${i}`, title: (b.mathlib || '').replace(/`/g, '').slice(0, 60), sub: 'mathlib', trust: 'mathlib' });
        edges.push([`o${i}`, `m${i}`, b.status === 'exact' ? null : b.status]);
      });
      graph = await dagSvg(nodes, edges, { direction: 'RIGHT', wrapAt: 34, idSuffix: c.key, label: 'bridges to mathlib' });
    }
    const ladder = c.ladder ? web.ladders[c.ladder] : null;
    const cg = gaps.filter((g) => g.concept === c.key);
    const SHOW = 25;
    const bridgeRow = (b) => `<tr><td>${inlineMd(b.coq.replace(/^TDLean\./, ''))}</td><td>${inlineMd(b.mathlib)}</td><td><div class="decls">${b.decls.slice(0, 3).map((d) => declChip(d, 1, short(d.name).split('.').slice(-2).join('.'))).join('')}</div></td><td>${statusBadge(b.status)}${b.status !== 'exact' ? `<div class="sub">${inlineMd(b.statusRaw).slice(0, 200)}</div>` : ''}</td><td class="num">${b.wave ?? '—'}</td></tr>`;
    write(`concepts/${c.key}.html`, page({
      title: c.title, active: 'Concepts', depth: 1, description: c.blurb, body: `
<div class="crumbs"><a href="index.html">Concepts</a> /</div>
<div class="kicker">Concept</div>
<h1 class="title">${esc(c.title)}</h1>
<div class="formula">${tex(c.tex)}</div>
<p class="dek">${inlineMd(c.blurb)}</p>
<div class="section cols"><div>
${graph ? `<div>${sectionHead('Bridges to mathlib', `${featured.length} most used of ${bs.length}`)}<figure class="panel-fig"><figcaption><span>Library side on the left, mathlib's on the right. Solid: exact · dashed: conditional · dotted: one-way. Click a box for its declaration.</span></figcaption><div class="scroll-x">${graph}</div></figure></div>` : ''}
${ladder ? `<div class="section">${sectionHead(esc(ladder.title))}<div class="panel-fig scroll-x">${await dagSvg(ladder.nodes.map((n) => ({ id: n.id, title: n.label, sub: n.short || null, trust: n.trust, href: n.trust === 'open' ? null : declHref(n.id, 1) })), ladder.edges, { direction: 'UP', wrapAt: 26, idSuffix: 'cl', label: ladder.title })}</div></div>` : ''}
${c.members.length ? `<div class="section">${sectionHead('Definitions in the library')}<div class="table-wrap"><table><thead><tr><th>Declaration</th><th>Trust</th><th class="num">Used by</th></tr></thead><tbody>
${c.members.map((m) => `<tr><td>${declChip(m, 1)}<div class="sub">${esc(stripOracle(m.doc)).slice(0, 160)}</div></td><td>${trustBadge(m.trust)}</td><td class="num">${nf(m.usedBy)}</td></tr>`).join('')}</tbody></table></div></div>` : ''}
${discByConcept(c.key).length ? `<div class="section">${sectionHead('Discoveries')}<div class="rows">${discByConcept(c.key).map((r) => discRow(r, 1)).join('')}</div></div>` : ''}
${cg.length ? `<div class="section">${sectionHead('Open gaps', '<a href="../queue.html">Queue →</a>')}<div class="rows">${cg.map((g) => gapRow(g, 1)).join('')}</div></div>` : ''}
${c.reached.length ? `<div class="section">${sectionHead('Results reached through these bridges', `${nf(c.reachCount)} theorems`)}<div class="table-wrap"><table><thead><tr><th>Theorem</th><th class="num">Via bridges</th><th class="num">Used by</th></tr></thead><tbody>
${c.reached.map((d) => `<tr><td>${declChip(d, 1)}<div class="sub">${esc(stripOracle(d.doc)).slice(0, 140)}</div></td><td class="num">${d.via}</td><td class="num">${d.usedBy}</td></tr>`).join('')}</tbody></table></div></div>` : ''}
<div class="section">${sectionHead(`All bridges`, `${bs.length}`)}<div class="table-wrap"><table><thead><tr><th>Library side</th><th>mathlib side</th><th>Bridge</th><th>Status</th><th class="num">Wave</th></tr></thead><tbody>
${bs.slice(0, SHOW).map(bridgeRow).join('')}</tbody></table></div>
${bs.length > SHOW ? `<details class="more"><summary>Show the other ${bs.length - SHOW}</summary><div class="table-wrap"><table><tbody>${bs.slice(SHOW).map(bridgeRow).join('')}</tbody></table></div></details>` : ''}</div>
</div>
<aside class="facts"><dl>
<dt>Bridges</dt><dd><div class="big">${c.count}</div><div style="margin:8px 0 6px">${statusBar(c)}</div><span class="small ink-2">${STATUS.map((s) => `${c.byStatus[s]} ${s}`).join(' · ')}</span></dd>
<dt>mathlib anchor</dt><dd>${c.anchor ? `<code>${esc(c.anchor)}</code><div class="small muted">${c.anchored ? 'reached by an exact bridge' : 'not yet reached exactly'}</div>` : '<strong>None.</strong> <span class="small muted">mathlib has no such type yet.</span>'}</dd>
<dt>Results reached</dt><dd>${nf(c.reachCount)} theorems</dd>
${c.waves.length ? `<dt>Porting waves</dt><dd>${c.waves[0]}–${c.waves[c.waves.length - 1]} <span class="small muted">(${c.waves.length} waves)</span></dd>` : ''}
${c.members.length ? `<dt>Library definitions</dt><dd><div class="decls">${c.members.map((m) => declChip(m, 1, last(m.name))).join('')}</div></dd>` : ''}
<dt>Explore</dt><dd><a href="../web.html">In the concept web →</a></dd>
</dl></aside></div>`,
    }));
  }
  write('concepts/index.html', page({
    title: 'Concepts', active: 'Concepts', depth: 1, body: `<div class="kicker">Index</div><h1 class="title">Concepts</h1>
<p class="dek">Curated labels over the bridge graph. Each concept has an anchor in mathlib and definitions in the library; its bridges are found automatically from the Lean index.</p>
<div class="section table-wrap"><table><thead><tr><th>Concept</th><th class="num">Bridges</th><th style="width:200px">Status mix</th><th>mathlib anchor</th><th class="num">Results reached</th></tr></thead><tbody>
${[...web.concepts].sort((a, b) => b.count - a.count).map((c) => `<tr><td><a href="${c.key}.html" style="font-family:var(--serif);font-size:17px">${esc(c.title)}</a></td><td class="num">${c.count}</td><td>${statusBar(c)}</td><td>${c.anchor ? `<code>${esc(c.anchor)}</code>` : '<strong>none</strong>'}</td><td class="num">${nf(c.reachCount)}</td></tr>`).join('')}
<tr><td class="muted">Unclaimed by any concept</td><td class="num">${web.bridges.filter((b) => !b.concepts.length).length}</td><td colspan="3" class="small muted">A registry gap: see <a href="../queue.html">the queue</a>.</td></tr>
</tbody></table></div>`,
  }));

  // ── Discoveries ──
  for (const r of discoveries) {
    let opened = '';
    if (r.opened.length) {
      const nodes = [
        ...r.declViews.map((d) => ({ id: d.name, title: last(d.name), sub: short(d.name).split('.').slice(0, -1).join('.'), trust: d.trust, highlight: true, href: declHref(d.name, 1) })),
        ...r.opened.map((d) => ({ id: d.name, title: last(d.name), sub: short(d.name).split('.').slice(0, -1).join('.'), trust: d.trust, href: declHref(d.name, 1) })),
      ];
      const edges = r.opened.flatMap((d) => r.declViews.filter((x) => (d.uses || []).includes(x.name)).map((x) => [x.name, d.name]));
      opened = await dagSvg(nodes, edges, { direction: 'UP', wrapAt: 30, idSuffix: r.slug, label: 'results built on this bridge' });
    }
    write(`discoveries/${r.slug}.html`, page({
      title: r.title, active: 'Discoveries', depth: 1, body: `
<div class="crumbs"><a href="index.html">Discoveries</a> / ${fmtDate(r.date)}</div>
<div class="kicker">${esc(r.kind)}${r.concepts?.length ? ` · ${r.concepts.map((k) => conceptLink(k, 1)).join(', ')}` : ''}</div>
<h1 class="title">${esc(r.title)}</h1>
<div class="meta-row">${r.status ? statusBadge(r.status) : ''}${trustBadge(r.trust)}<span>${esc(r.ours || '')} ↔ ${esc(r.theirs || '')}</span></div>
<div class="section cols"><div>
<div class="prose">${paraMd(r.body)}</div>
<div class="section">${sectionHead(`Statement${r.declViews.length > 1 ? 's' : ''}`)}
${r.declViews.map((d) => `<div style="margin-bottom:6px">${declChip(d, 1)}</div>${lean(`${d.kind} ${last(d.name)} : ${d.type}`)}`).join('')}</div>
${opened ? `<div class="section">${sectionHead('What it opened', 'the most-used theorems built directly on it')}<div class="panel-fig scroll-x">${opened}</div></div>` : ''}
</div>
<aside class="facts"><dl>
<dt>Library side</dt><dd>${inlineMd(r.ours || '—')}</dd>
<dt>mathlib side</dt><dd>${inlineMd(r.theirs || '—')}</dd>
<dt>Source</dt><dd>${esc(r.source)}</dd>
${r.introduced ? `<dt>Introduced in</dt><dd><code>${esc(r.introduced.split(' ')[0])}</code> <span class="small ink-2">${esc(r.introduced.split(' ').slice(1).join(' ')).slice(0, 120)}</span></dd>` : ''}
<dt>Axioms</dt><dd>${[...new Set(r.declViews.flatMap((d) => d.axioms))].sort().map((a) => `<code>${esc(a)}</code>`).join(' ') || '<span class="muted">none</span>'}</dd>
<dt>Record</dt><dd class="small"><code>${esc(r.file)}</code><div class="muted">append-only</div></dd>
</dl></aside></div>`,
    }));
  }
  write('discoveries/index.html', page({
    title: 'Discoveries', active: 'Discoveries', depth: 1, body: `<div class="kicker">The record</div><h1 class="title">Discoveries</h1>
<p class="dek">One file per finding under <code>kb/discoveries/</code>, append-only, each re-verified against the Lean index on every build. Obstructions (one-way bridges, counterexamples) are findings too.</p>
<div class="section rows">${discoveries.slice().reverse().map((r) => discRow(r, 1)).join('')}</div>
${attempts.length ? `<div class="section">${sectionHead('Attempts')}<div class="rows">${attempts.map((r) => discRow(r, 1)).join('')}</div></div>` : ''}`,
  }));

  // ── Ladders, queue ──
  const ladderParts = [];
  for (const [k, l] of Object.entries(web.ladders)) {
    const closed = l.nodes.filter((n) => n.trust === 'kernel-checked').length, open = l.nodes.filter((n) => n.trust === 'open').length;
    ladderParts.push(`<div class="section" id="${k}">${sectionHead(esc(l.title), `${closed} closed${open ? ` · ${open} open` : ''}`)}<div class="panel-fig scroll-x">${await dagSvg(l.nodes.map((n) => ({ id: n.id, title: n.label, sub: n.short || null, trust: n.trust, href: n.trust === 'open' ? null : declHref(n.id, 0) })), l.edges, { direction: 'UP', wrapAt: 28, idSuffix: k, label: l.title })}</div></div>`);
  }
  write('ladders.html', page({ title: 'Ladders', active: 'Ladders', body: `<div class="kicker">Curated chains</div><h1 class="title">Ladders</h1><p class="dek">Headline results in dependency order (<code>mcp/ladders.json</code>), with edges computed from Lean. Open rungs, dashed, are the factory's deepest targets.</p>${ladderParts.join('')}` }));

  write('queue.html', page({
    title: 'Queue', active: 'Queue', body: `<div class="kicker">Computed ${fmtDate(date)}</div><h1 class="title">The queue</h1>
<p class="dek">Gaps in the web: missing anchors, bijections that should be ring isomorphisms, one-way bridges, open rungs, unclaimed bridges. Targets only. Nothing here has been attempted yet.</p>
<div class="section table-wrap"><table><thead><tr><th class="num">Priority</th><th>Kind</th><th>Target</th><th>Concept</th></tr></thead><tbody>
${gaps.map((g) => `<tr><td class="num">${g.priority}</td><td><span class="badge kind">${esc(g.kind)}</span></td><td><strong>${esc(g.title)}</strong><div class="sub">${esc(g.detail)}</div></td><td class="small">${g.concept ? conceptLink(g.concept, 0) : '—'}</td></tr>`).join('')}
</tbody></table></div>`,
  }));

  // ── Concept web ──
  const webData = {
    concepts: web.concepts.map((c) => ({ key: c.key, title: c.title, count: c.count, byStatus: c.byStatus, anchor: c.anchor, anchored: c.anchored, reach: c.reachCount })),
    links: web.links,
    bridges: Object.fromEntries(web.concepts.map((c) => [c.key, c.bridges.map((id) => bridgeById.get(id)).sort((a, b) => reachOf(b) - reachOf(a)).slice(0, 40)
      .map((b) => ({ ours: b.coq.replace(/`/g, '').replace(/^TDLean\./, ''), theirs: b.mathlib.replace(/`/g, ''), decl: short(b.decls[0].name), href: declHref(b.decls[0].name, 0), status: b.status, trust: b.trust }))])),
  };
  write('web.html', page({
    title: 'Concept web', active: 'The library', body: `<div class="kicker">Explore</div><h1 class="title">The concept web</h1>
<p class="dek">Concepts sized by bridge count, linked when a declaration in one's bridges uses one in the other's. Click a concept for its bridges; double-click to unfold it into library ↔ mathlib pairs.</p>
<div class="filters" role="toolbar" aria-label="Filters"><span>Links</span><button class="chip" data-min="1" aria-pressed="false">all</button><button class="chip" data-min="10" aria-pressed="true">≥ 10</button><button class="chip" data-min="50" aria-pressed="false">≥ 50</button>
<span style="margin-left:12px">View</span><button class="chip" id="tableToggle" aria-pressed="false">table</button>
<span class="legend" style="margin-left:auto"><span class="legend-item"><svg width="12" height="12" aria-hidden="true"><circle cx="6" cy="6" r="5" fill="var(--series-1)"/></svg> library side</span><span class="legend-item"><svg width="12" height="12" aria-hidden="true"><rect x="1" y="1" width="10" height="10" fill="var(--series-2)"/></svg> mathlib side</span><span class="legend-item"><svg width="22" height="10" aria-hidden="true"><line x1="1" y1="5" x2="21" y2="5" stroke="var(--muted)" stroke-width="2" stroke-dasharray="6 3"/></svg> conditional</span></span></div>
<div class="web-shell"><div><div id="cy" role="img" aria-label="Concept web graph"></div>
<div id="tableView" hidden class="table-wrap"><table><thead><tr><th>Concept</th><th>Concept</th><th class="num">Link weight</th></tr></thead><tbody>${[...web.links].sort((a, b) => b.weight - a.weight).map((l) => `<tr><td>${conceptLink(l.a, 0)}</td><td>${conceptLink(l.b, 0)}</td><td class="num">${l.weight}</td></tr>`).join('')}</tbody></table></div></div>
<aside class="panel" id="panel" aria-live="polite"><h3>Select a concept</h3><p class="small ink-2">Each concept shows its bridges, their status (exact, conditional, one-way) and their trust. Every edge here is a Lean declaration.</p></aside></div>`,
    scripts: `<script src="assets/vendor/cytoscape.min.js"></script><script src="assets/vendor/layout-base.js"></script><script src="assets/vendor/cose-base.js"></script><script src="assets/vendor/cytoscape-fcose.js"></script>
<script>window.KB_WEB=${JSON.stringify(webData).replace(/</g, '\\u003c')};</script><script src="assets/web.js"></script>`,
  }));

  // ── Course: the season calendar, and one page per published lesson ──
  const gPatsC = termPatterns(model.glossary, model.curriculumByKey);
  const ROMAN = ['I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII', 'IX', 'X', 'XI', 'XII'];
  write('issues/index.html', page({
    title: 'Contents', active: 'All issues', depth: 1, description: 'Every issue of 10 min math, past and coming.', body: `<div class="centered" style="text-align:center"><div class="kicker">10 min math</div>
<h1 class="title centered">All issues</h1>
<p class="dek centered">One small piece of mathematics a day, about ten minutes each. Past issues are linked; the dates show what is coming.</p></div>
<div class="section">${season.units.map((u, k) => `<section class="part" id="${u.id}"><div class="part-head"><div class="part-no">Topic</div><h2>${esc(u.title)}</h2><p>${esc(u.blurb)}</p></div><ol class="toc-lines">${u.lessons.map((l) => tocLine(l, 1, { question: true })).join('')}</ol></section>`).join('')}</div>`,
  }));
  for (const L of model.lessons) {
    const i = season.order.findIndex((l) => l.id === L.id);
    const prev = season.order[i - 1], next = season.order[i + 1];
    const nextPub = next && schedule.lessons[next.id]?.status === 'published' && schedule.lessons[next.id].date <= date;
    write(`issues/${i + 1}.html`, page({
      title: L.title, active: 'All issues', depth: 1, description: L.question, body: `${issueHtml(L, 1, { permalink: false })}
<div class="l-pager chapter-pager">${prev ? `<a href="${model.lessonNumber(prev.id)}.html">← ${esc(prev.title)}</a>` : '<span></span>'}${next ? (nextPub ? `<a href="${model.lessonNumber(next.id)}.html">${esc(next.title)} →</a>` : '<span></span>') : '<span></span>'}</div>`,
    }));
  }
  write('newsletter/index.html', page({
    title: 'Emails', active: 'All issues', depth: 1, body: `<div class="kicker">The daily email</div><h1 class="title">Every issue, as it was sent</h1><p class="dek">Each day's ten minutes also goes out as an email. These are the emails so far.</p>
<div class="section rows">${model.lessons.slice().reverse().map((l) => `<div class="row"><a class="t" href="${l.date}.html">No. ${model.lessonNumber(l.id)} · ${esc(l.title)}</a><span class="date">${fmtDate(l.date)}</span></div>`).join('')}</div>`,
  }));

  // ── Words: every word defined by a published lesson, and the ones the season will define ──
  const { glossary, curriculumByKey } = model;
  const gPats = termPatterns(glossary, curriculumByKey);
  const seasonTerms = season.order.flatMap((l) => l.terms.map((k) => ({ k, l })));
  write('glossary/index.html', page({
    title: 'Words', active: 'Words', depth: 1, description: 'Every word 10 min math has explained, in the order it appeared.', body: `<div class="kicker">The glossary</div><h1 class="title">Words, in the order you learn them</h1>
<p class="dek">Each issue introduces a word or two and defines it once. Words already explained are linked wherever they appear later. ${glossary.size} of ${seasonTerms.length} so far.</p>
${(() => { const lw = model.lessons.flatMap((l) => (l.lean?.new || []).map((w) => ({ ...w, l }))); return lw.length ? `<div class="section"><div class="section-head"><h2>Lean, so far</h2></div><div class="path">${lw.map((w) => `<div class="step done"><span class="n"></span><div><span class="st"><code>${esc(w.token)}</code></span><p>${esc(w.meaning)}</p><span class="small muted">No. ${model.lessonNumber(w.l.id)}: <a href="${issueHref(w.l.id, 1)}">${esc(w.l.title)}</a></span></div></div>`).join('')}</div></div>` : ''; })()}
<div class="section"><div class="section-head"><h2>Mathematics</h2></div><div class="path">${seasonTerms.map(({ k, l }, i) => { const e = glossary.get(k); const t = curriculumByKey.get(k); const d = schedule.lessons[l.id]?.date;
      return `<div class="step ${e ? 'done' : 'later'}"><span class="n">${String(i + 1).padStart(2, '0')}</span><div>${e ? `<a class="st" href="${k}.html">${esc(e.term)}</a><p>${esc(e.definition)}</p><span class="small muted">No. ${model.lessonNumber(l.id)}: <a href="${issueHref(l.id, 1)}">${esc(l.title)}</a></span>` : `<span class="st">${esc(t?.term || k)}</span><p class="small muted">Coming in No. ${model.lessonNumber(l.id)}, ${esc(l.title)}, on ${fmtDay(d)}.</p>`}</div></div>`; }).join('')}</div></div>`,
  }));
  for (const [k, e] of glossary) {
    const L = model.lessons.find((l) => l.id === e.lesson);
    const later = model.lessons.filter((l) => l.date > e.date && JSON.stringify(l).toLowerCase().includes(String(e.term).toLowerCase())).slice(0, 6);
    const used = new Set([k]);
    write(`glossary/${k}.html`, page({
      title: e.term, active: 'Words', depth: 1, description: e.definition, body: `<div class="crumbs"><a href="index.html">Words</a> /</div>
<div class="kicker">Introduced in No. ${model.lessonNumber(e.lesson)} · ${fmtDay(e.date)}</div>
<h1 class="title"><em>${esc(e.term)}</em></h1>
<div class="section cols"><div>
<div class="prose"><p>${linkTerms(e.definition, gPats, (x) => `${x}.html`, used)}</p></div>
<div class="section">${sectionHead('Example')}<div class="prose"><p>${linkTerms(e.example, gPats, (x) => `${x}.html`, used)}</p></div></div>
</div>
<aside class="facts"><dl>
<dt>Explained in</dt><dd><a href="${issueHref(e.lesson, 1)}">${esc(L?.title || e.lesson)}</a><div class="small muted">${fmtDate(e.date)}</div></dd>
${later.length ? `<dt>Used again in</dt><dd>${later.map((l) => `<a href="${issueHref(l.id, 1)}">${esc(l.title)}</a>`).join('<br>')}</dd>` : ''}
${curriculumByKey.get(k)?.concept ? `<dt>See it in the library</dt><dd>${conceptLink(curriculumByKey.get(k).concept, 1)}</dd>` : ''}
</dl></aside></div>`,
    }));
  }

  // ── Declaration pages (last: they close over everything mentioned above, plus the editorial and new bridges) ──
  for (const it of [editorial?.headline, ...(editorial?.stories || []), ...(editorial?.corrections || [])].filter(Boolean)) it.cites.forEach((n) => wanted.add(n));
  for (const b of model.fresh) b.decls.forEach((d) => wanted.add(d.name));
  for (const n of model.featured.keys()) wanted.add(n);
  for (const l of model.lessons) for (const n of [...l.entry.anchors, ...(l.cites || [])]) wanted.add(n);
  const pages = new Set([...wanted].filter((n) => ix.byName.has(n)));
  for (const n of [...pages]) {
    const d = ix.byName.get(n);
    for (const u of d.uses || []) if (ix.byName.has(u)) pages.add(u);
    for (const u of [...(d.used_by || [])].sort((a, b) => usedBy(b) - usedBy(a)).slice(0, 8)) pages.add(u);
  }
  const bridgesOf = new Map();
  for (const b of web.bridges) for (const d of b.decls) { if (!bridgesOf.has(d.name)) bridgesOf.set(d.name, []); bridgesOf.get(d.name).push(b); }
  const rungOf = new Map();
  for (const [k, l] of Object.entries(web.ladders)) for (const nd of l.nodes) rungOf.set(nd.id, { key: k, title: l.title, label: nd.label });
  const srcCache = new Map();
  const source = (d) => {
    const f = path.join(model.root, d.file);
    if (!srcCache.has(f)) srcCache.set(f, fs.existsSync(f) ? fs.readFileSync(f, 'utf8').split('\n') : null);
    const lines = srcCache.get(f);
    if (!lines) return null;
    const end = Math.min(d.end_line || d.line, d.line + 79);
    return { text: lines.slice(d.line - 1, end).join('\n'), truncated: (d.end_line || d.line) > end };
  };
  const nameLink = (u, depth) => {
    const e = ix.byName.get(u);
    if (!e) return `<span class="decl">${esc(short(u))}</span>`;
    return pages.has(u) ? declChip(e, depth) : `<span class="decl" title="${esc(u)}"><span class="${e.trust === 'kernel-checked' ? 'ok' : 'bad'}">${e.trust === 'kernel-checked' ? '✓' : '✕'}</span>${esc(short(u))}</span>`;
  };
  for (const n of pages) {
    const d = ix.byName.get(n);
    const parts = short(n).split('.');
    const src = source(d);
    const oracle = oracleOf(d.doc);
    const bs = bridgesOf.get(n) || [];
    const rung = rungOf.get(n);
    const users = [...(d.used_by || [])].sort((a, b) => usedBy(b) - usedBy(a));
    const deps = (d.uses || []).filter((u) => ix.byName.has(u));
    write(`decl/${declSlug(n)}.html`, page({
      title: last(n), depth: 1, description: stripOracle(d.doc).slice(0, 160), body: `
<div class="crumbs">${esc(parts.slice(0, -1).join(' / '))}</div>
<div class="kicker">${esc(d.kind)}${bs.length ? ' · bridge' : ''}${rung ? ' · ladder rung' : ''}</div>
<h1 class="title mono">${esc(last(n))}</h1>
<div class="meta-row">${trustBadge(d.trust)}${bs.map((b) => statusBadge(b.status)).slice(0, 1).join('')}<span class="mono small">${esc(n)}</span></div>
<div class="section cols"><div>
${stripOracle(d.doc) ? `<div class="prose" style="margin-bottom:22px">${paraMd(stripOracle(d.doc))}</div>` : ''}
${sectionHead('Statement')}${lean(`${d.kind} ${last(n)} : ${d.type}`)}
${bs.length ? `<div class="section">${sectionHead('Bridges')}<div class="rows">${bs.map((b) => `<div class="row"><span class="t">${esc(b.coq.replace(/`/g, '').replace(/^TDLean\./, ''))} ↔ ${esc(b.mathlib.replace(/`/g, ''))}</span>${statusBadge(b.status)}<div class="m">${b.concepts.map((k) => conceptLink(k, 1)).join(' · ') || 'no concept'}${b.wave ? ` · wave ${b.wave}` : ''}${b.status !== 'exact' ? ` · ${esc(b.statusRaw.replace(/`/g, '')).slice(0, 160)}` : ''}</div></div>`).join('')}</div></div>` : ''}
${src ? `<div class="section source">${sectionHead('Source', `${esc(d.file)}:${d.line}`)}${lean(src.text)}${src.truncated ? `<div class="small muted">First 80 lines of ${(d.end_line || d.line) - d.line + 1}.</div>` : ''}</div>` : ''}
</div>
<aside class="facts"><dl>
${model.featured.has(n) ? `<dt>Taught in</dt><dd><a href="${issueHref(model.featured.get(n).id, 1)}">No. ${model.lessonNumber(model.featured.get(n).id)}: ${esc(model.featured.get(n).title)}</a></dd>` : ''}
<dt>Trust</dt><dd>${trustBadge(d.trust)}</dd>
<dt>Axioms</dt><dd>${(d.axioms || []).length ? [...d.axioms].sort().map((a) => `<code>${esc(a)}</code>`).join(' ') : '<strong>none</strong>'}</dd>
${oracle ? `<dt>Rocq source</dt><dd><code>${esc(oracle)}</code></dd>` : ''}
${rung ? `<dt>Ladder</dt><dd><a href="../ladders.html#${rung.key}">${esc(rung.title.split(':')[0])}</a><div class="small ink-2">${esc(rung.label)}</div></dd>` : ''}
<dt>Location</dt><dd class="small"><code>${esc(d.file)}:${d.line}</code></dd>
<dt>Uses · ${deps.length}</dt><dd><div class="decls">${deps.slice(0, 24).map((u) => nameLink(u, 1)).join('') || '<span class="muted small">nothing in the library</span>'}${deps.length > 24 ? `<span class="small muted">+${deps.length - 24} more</span>` : ''}</div></dd>
<dt>Used by · ${nf(users.length)}</dt><dd><div class="decls">${users.slice(0, 24).map((u) => nameLink(u, 1)).join('') || '<span class="muted small">nothing yet</span>'}${users.length > 24 ? `<span class="small muted">+${nf(users.length - 24)} more</span>` : ''}</div></dd>
</dl></aside></div>`,
    }));
  }
  return { declPages: pages.size };
}
