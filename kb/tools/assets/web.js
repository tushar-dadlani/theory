// Concept web: Cytoscape + fcose. Data in window.KB_WEB (written by build.mjs).
(function () {
  const D = window.KB_WEB;
  const css = (v) => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const maxCount = Math.max(...D.concepts.map((c) => c.count));
  const maxW = Math.max(...D.links.map((l) => l.weight));
  let minWeight = 10;
  const expanded = new Set();

  const elements = [
    ...D.concepts.map((c) => ({ data: { id: c.key, label: `${c.title}\n${c.count}`, kind: 'concept', size: 34 + 70 * Math.sqrt(c.count / maxCount), anchored: c.anchored ? 1 : 0 } })),
    ...D.links.map((l) => ({ data: { id: `${l.a}~${l.b}`, source: l.a, target: l.b, weight: l.weight, kind: 'link', w: 1 + 7 * Math.sqrt(l.weight / maxW) } })),
  ];

  cytoscape.use(cytoscapeFcose);
  const cy = cytoscape({
    container: document.getElementById('cy'),
    elements,
    wheelSensitivity: 0.25,
    minZoom: 0.3,
    maxZoom: 3,
  });

  function style() {
    cy.style([
      { selector: 'node[kind="concept"]', style: {
        width: 'data(size)', height: 'data(size)', 'background-color': css('--surface-2'), 'border-width': 1.5, 'border-color': css('--axis'),
        label: 'data(label)', 'text-wrap': 'wrap', 'text-valign': 'center', 'text-halign': 'center', 'font-family': 'Inter, system-ui, sans-serif',
        'font-size': 11, 'font-weight': 600, color: css('--text-primary'), 'text-max-width': 110 } },
      { selector: 'node[kind="concept"][anchored = 0]', style: { 'border-style': 'dashed' } },
      { selector: 'node[kind="concept"]:selected', style: { 'border-color': css('--series-1'), 'border-width': 3 } },
      { selector: 'node[kind="ours"]', style: { shape: 'ellipse', width: 12, height: 12, 'background-color': css('--series-1'), 'border-width': 2, 'border-color': css('--surface-1'),
        label: 'data(label)', 'font-size': 9, color: css('--text-secondary'), 'text-valign': 'bottom', 'text-margin-y': 3, 'text-max-width': 120, 'text-wrap': 'ellipsis' } },
      { selector: 'node[kind="theirs"]', style: { shape: 'rectangle', width: 11, height: 11, 'background-color': css('--series-2'), 'border-width': 2, 'border-color': css('--surface-1'),
        label: 'data(label)', 'font-size': 9, color: css('--text-secondary'), 'text-valign': 'bottom', 'text-margin-y': 3, 'text-max-width': 120, 'text-wrap': 'ellipsis' } },
      { selector: 'edge[kind="link"]', style: { width: 'data(w)', 'line-color': css('--axis'), 'curve-style': 'bezier', opacity: 0.8 } },
      { selector: 'edge[kind="link"]:selected, edge.hl', style: { 'line-color': css('--series-1'), opacity: 1 } },
      { selector: 'edge[kind="bridge"]', style: { width: 1.5, 'line-color': css('--text-muted'), 'curve-style': 'straight', 'target-arrow-shape': 'none' } },
      { selector: 'edge[kind="bridge"][status="cond"]', style: { 'line-style': 'dashed' } },
      { selector: 'edge[kind="bridge"][status="one-way"]', style: { 'line-style': 'dotted', 'target-arrow-shape': 'triangle', 'target-arrow-color': css('--text-muted') } },
      { selector: 'edge[kind="member"]', style: { width: 1, 'line-color': css('--grid'), 'curve-style': 'straight' } },
      { selector: '.hidden', style: { display: 'none' } },
      { selector: '.faded', style: { opacity: 0.18 } },
    ]);
  }
  style();
  document.addEventListener('kb-theme', style);
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', style);

  const layout = (fit = true) => cy.layout({ name: 'fcose', quality: 'proof', animate: true, animationDuration: 500, randomize: false, fit, padding: 30,
    nodeRepulsion: (n) => (n.data('kind') === 'concept' ? 9000 : 1200), idealEdgeLength: (e) => (e.data('kind') === 'link' ? 170 - 60 * Math.sqrt(e.data('weight') / maxW) : 40),
    edgeElasticity: (e) => (e.data('kind') === 'link' ? 0.2 : 0.8), nodeSeparation: 60 }).run();

  function applyFilter() {
    cy.edges('[kind="link"]').forEach((e) => e.toggleClass('hidden', e.data('weight') < minWeight));
  }
  applyFilter();
  layout();

  // Side panel
  const panel = document.getElementById('panel');
  const trust = (t) => (t === 'kernel-checked' ? '<span class="badge trust-good"><span aria-hidden="true">✓</span> kernel-checked</span>' : `<span class="badge trust-critical"><span>✕</span> ${esc(t)}</span>`);
  const status = (s) => `<span class="badge status status-${s}"><span aria-hidden="true">${{ exact: '═', cond: '╌', 'one-way': '→' }[s]}</span> ${s}</span>`;
  function showConcept(key) {
    const c = D.concepts.find((x) => x.key === key);
    const bs = D.bridges[key] || [];
    const nbrs = D.links.filter((l) => l.a === key || l.b === key).sort((a, b) => b.weight - a.weight).slice(0, 5);
    panel.innerHTML = `<div class="kicker">Concept</div><h3>${esc(c.title)}</h3>
      <p class="small secondary">${c.count} bridges: ${c.byStatus.exact} exact · ${c.byStatus.cond} cond · ${c.byStatus['one-way']} one-way.<br>
      Anchor: ${c.anchor ? `<code>${esc(c.anchor)}</code>` : '<strong>none in mathlib</strong>'} · reaches ${c.reach.toLocaleString()} theorems.</p>
      <p class="small"><a href="concepts/${key}.html">Open concept page →</a> · <a href="#" id="expand">${expanded.has(key) ? 'collapse' : 'expand in graph'}</a></p>
      <p class="small secondary" style="margin-bottom:4px">Strongest links</p>
      ${nbrs.map((l) => { const o = l.a === key ? l.b : l.a; return `<div class="small">${esc(D.concepts.find((x) => x.key === o).title)} <span class="muted">· ${l.weight}</span></div>`; }).join('')}
      <p class="small secondary" style="margin:14px 0 0">Most-used bridges</p>
      ${bs.slice(0, 14).map((b) => `<div class="row"><span class="t">${esc(b.ours).slice(0, 70)} ↔ ${esc(b.theirs).slice(0, 80)}</span><div class="m">${status(b.status)} ${trust(b.trust)}</div><div class="m"><a class="decl" href="${b.href}">${esc(b.decl)}</a></div></div>`).join('')}`;
    panel.querySelector('#expand').onclick = (e) => { e.preventDefault(); toggleExpand(key); showConcept(key); };
  }

  function toggleExpand(key) {
    if (expanded.has(key)) {
      cy.remove(cy.nodes(`[owner="${key}"]`));
      expanded.delete(key);
      return layout(false);
    }
    expanded.add(key);
    const bs = (D.bridges[key] || []).slice(0, 12);
    const add = [];
    bs.forEach((b, i) => {
      const o = `${key}::o${i}`, t = `${key}::t${i}`;
      add.push({ data: { id: o, label: b.ours, kind: 'ours', owner: key } }, { data: { id: t, label: b.theirs, kind: 'theirs', owner: key } });
      add.push({ data: { id: `${o}-m`, source: key, target: o, kind: 'member', owner: key } });
      add.push({ data: { id: `${o}-b`, source: o, target: t, kind: 'bridge', status: b.status, owner: key } });
    });
    const p = cy.getElementById(key).position();
    cy.add(add).nodes().forEach((n) => { if (n.data('owner') === key) n.position({ x: p.x + (Math.random() - 0.5) * 80, y: p.y + (Math.random() - 0.5) * 80 }); });
    layout(false);
  }

  cy.on('tap', 'node[kind="concept"]', (e) => {
    const n = e.target;
    cy.elements().removeClass('faded hl');
    cy.elements().not(n.closedNeighborhood()).not('[owner]').addClass('faded');
    n.connectedEdges('[kind="link"]').addClass('hl');
    showConcept(n.id());
  });
  cy.on('dbltap', 'node[kind="concept"]', (e) => { toggleExpand(e.target.id()); showConcept(e.target.id()); });
  cy.on('tap', (e) => { if (e.target === cy) cy.elements().removeClass('faded hl'); });
  cy.on('mouseover', 'node[kind="ours"], node[kind="theirs"]', (e) => { document.getElementById('cy').title = e.target.data('label'); });

  // Filters
  document.querySelectorAll('.chip[data-min]').forEach((b) => b.addEventListener('click', () => {
    document.querySelectorAll('.chip[data-min]').forEach((x) => x.setAttribute('aria-pressed', String(x === b)));
    minWeight = +b.dataset.min;
    applyFilter();
  }));
  const tbtn = document.getElementById('tableToggle');
  tbtn.addEventListener('click', () => {
    const on = tbtn.getAttribute('aria-pressed') !== 'true';
    tbtn.setAttribute('aria-pressed', String(on));
    document.getElementById('tableView').hidden = !on;
    document.getElementById('cy').hidden = on;
  });
})();
