// The editorial board: a local web page where an editor reviews drafts and publishes the day's lesson.
//   node kb/tools/press.mjs board [--port=8790]  →  http://127.0.0.1:8790/
//
// Columns follow the stages (commissioned → drafted → checked → approved → published). Each lesson opens
// as a preview exactly as it will publish, with the fact-check run live, its history and the editor's
// notes. Actions: approve, send back with a note (the writer reads it on its next draft), re-check,
// publish. Drafts are never deleted: publishing copies a draft into kb/issues/lessons/.
// Binds to 127.0.0.1 only; every action carries a per-session token, so other sites cannot trigger it.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { spawn } from 'node:child_process';
import { loadIndex } from './lib/web.mjs';
import { initRender, lean, esc } from './lib/render.mjs';
import { termPatterns, linkTerms } from './lib/glossary-link.mjs';
import { STAGES, paths, loadSeason, loadSchedule, saveSchedule, setStage, draftOf, publishedUpTo, checkDraft, editorNotes, publishDue } from './lib/press.mjs';
import { lessonBody, lessonAnswer } from './render/lesson.mjs';
import { declSlug } from './render/site.mjs';

const fmt = (d) => (d ? new Date(d + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'short', day: 'numeric', month: 'short' }) : '—');
const STAGE_LABEL = { commissioned: 'Commissioned', drafted: 'Needs work', checked: 'Ready for review', approved: 'Approved', published: 'Published' };

export async function startBoard({ KB, ROOT, port = 8790, today: fixedToday }) {
  await initRender();
  const ix = loadIndex(ROOT);
  const TOKEN = crypto.randomBytes(16).toString('hex');
  const SITE = path.join(KB, 'site');
  const curriculum = JSON.parse(fs.readFileSync(path.join(KB, 'curriculum.json'), 'utf8'));
  const curriculumByKey = new Map(curriculum.terms.map((t) => [t.key, t]));
  const today = () => fixedToday || new Date().toISOString().slice(0, 10);
  let building = null; // status line of the last site build
  const state = () => ({ season: loadSeason(KB), sch: loadSchedule(KB) });

  const shell = (title, body) => `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · Editorial board</title><link rel="stylesheet" href="/site/assets/board.css"><style>
.board{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:14px;align-items:start}
@media(max-width:1100px){.board{grid-template-columns:1fr 1fr}}
.col{background:var(--panel);border-radius:10px;padding:12px;min-height:120px}
.col h3{font:600 12px/1 var(--sans);letter-spacing:.1em;text-transform:uppercase;color:var(--ink-2);margin:2px 0 12px;display:flex;justify-content:space-between}
.card{display:block;background:var(--surface);border:1px solid var(--rule);border-radius:8px;padding:10px 12px;margin-bottom:8px;color:var(--ink)}
.card:hover{text-decoration:none;border-color:var(--ink-2)}
.card .d{font:600 11px var(--sans);color:var(--muted);display:flex;justify-content:space-between}
.card .t{font-family:var(--serif);font-size:16px;line-height:1.25;margin:4px 0 2px}
.card.today{border-color:var(--link);box-shadow:0 0 0 1px var(--link)}
.card .note{font-size:12px;color:var(--critical);margin-top:4px}
.toolbar{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin:18px 0 22px}
button,.btn{font:600 13px var(--sans);border-radius:999px;padding:8px 16px;border:1px solid var(--ink);background:var(--ink);color:var(--page);cursor:pointer}
button.secondary,.btn.secondary{background:transparent;color:var(--ink)}
button:disabled{opacity:.35;cursor:not-allowed}
.flash{padding:10px 14px;border-radius:8px;background:var(--accent-wash);margin:0 0 16px;font-size:14px;white-space:pre-wrap}
.problems li{color:var(--critical);margin:4px 0;font-size:14px}
.ok{color:var(--good-ink);font-weight:600}
textarea{width:100%;min-height:90px;font:15px var(--sans);padding:10px;border-radius:8px;border:1px solid var(--rule-strong);background:var(--surface);color:var(--ink)}
.hist{font-size:13px;color:var(--ink-2)}.hist div{padding:4px 0;border-bottom:1px solid var(--rule)}
.preview{background:var(--surface);border:1px solid var(--rule);border-radius:14px;padding:28px 34px}
</style></head><body>
<header class="masthead"><div class="masthead-in"><a class="wordmark" href="/">10 min math<span>Editorial board</span></a>
<nav class="nav"><a href="/">Board</a><a href="/site/index.html">Published site</a></nav><span class="spacer"></span><span class="small muted">Today: ${fmt(today())}</span></div></header>
<main>${body}</main></body></html>`;

  const form = (action, label, { cls = '', disabled = false, extra = '' } = {}) =>
    `<form method="post" action="${action}" style="display:inline">${extra}<input type="hidden" name="token" value="${TOKEN}"><button class="${cls}"${disabled ? ' disabled' : ''}>${label}</button></form>`;

  function boardPage(flash) {
    const { season, sch } = state();
    const t = today();
    const cols = Object.fromEntries(STAGES.map((s) => [s, []]));
    for (const l of season.order) { const e = sch.lessons[l.id]; if (e) cols[e.status].push({ l, e }); }
    cols.published.reverse();
    const todays = season.order.find((l) => sch.lessons[l.id]?.date === t);
    const te = todays && sch.lessons[todays.id];
    const due = season.order.filter((l) => { const e = sch.lessons[l.id]; return e && e.status !== 'published' && e.date <= t; });
    const card = ({ l, e }) => { const notes = editorNotes(sch, l.id); const lastNote = e.status === 'drafted' ? notes[notes.length - 1] : null;
      return `<a class="card${e.date === t ? ' today' : ''}" href="/lesson/${l.id}"><div class="d"><span>No. ${season.order.findIndex((x) => x.id === l.id) + 1}</span><span>${e.date === t ? 'Today' : fmt(e.date)}</span></div><div class="t">${esc(l.title)}</div>${lastNote ? `<div class="note">Sent back: ${esc(lastNote.note.slice(0, 80))}</div>` : ''}</a>`; };
    return shell('Board', `<div class="kicker">${season.order.length} issues on the list</div><h1 class="title" style="font-size:38px">Editorial board</h1>
${flash ? `<div class="flash">${esc(flash)}</div>` : ''}
<div class="toolbar">
${todays ? `<span>Today's issue: <a href="/lesson/${todays.id}"><strong>${esc(todays.title)}</strong></a> · <span class="badge kind">${esc(STAGE_LABEL[te.status])}</span></span>` : '<span>No issue scheduled today.</span>'}
${form('/publish', due.length ? `Publish today (${due.filter((l) => sch.lessons[l.id].status === 'approved').length} approved)` : 'Nothing to publish', { disabled: !due.some((l) => sch.lessons[l.id].status === 'approved') })}
${building ? `<span class="small muted">${esc(building)}</span>` : ''}
</div>
${due.some((l) => sch.lessons[l.id].status !== 'approved') ? `<p class="small" style="color:var(--critical)">Due and not approved: ${due.filter((l) => sch.lessons[l.id].status !== 'approved').map((l) => `${l.id} (${STAGE_LABEL[sch.lessons[l.id].status]})`).join(', ')}. These will not go out until approved.</p>` : ''}
<div class="board">${STAGES.map((s) => `<section class="col"><h3><span>${STAGE_LABEL[s]}</span><span>${cols[s].length}</span></h3>${cols[s].slice(0, s === 'commissioned' ? 12 : 40).map(card).join('')}${s === 'commissioned' && cols[s].length > 12 ? `<p class="small muted">and ${cols[s].length - 12} more</p>` : ''}</section>`).join('')}</div>
<p class="small muted" style="margin-top:20px">Drafts come from <code>press.mjs run</code> (the writer agent) or by hand in <code>kb/issues/drafts/</code>. Approved lessons go out on their date when you press Publish, or automatically with <code>press.mjs run --auto-approve</code>.</p>`);
  }

  function lessonPage(id, flash) {
    const { season, sch } = state();
    const entry = season.byId.get(id), e = sch.lessons[id];
    if (!entry || !e) return null;
    const L = draftOf(KB, id);
    const prev = new Date(Date.parse(e.date + 'T12:00:00Z') - 864e5).toISOString().slice(0, 10);
    const published = publishedUpTo(KB, season, sch, prev);
    const glossary = new Map(published.flatMap((p) => (p.terms || []).map((t) => [t.key, { ...t }])));
    const check = L ? checkDraft(KB, ix, season, sch, id) : null;
    let preview = '';
    if (L) {
      const used = new Set((L.terms || []).map((t) => t.key));
      const G = (txt) => linkTerms(txt || '', termPatterns(glossary, curriculumByKey), (k) => `/site/glossary/${k}.html`, used);
      const chip = (n) => `<a class="decl" href="/site/decl/${declSlug(n)}.html"><span class="ok">✓</span>${esc(n.replace(/^TDLean\./, ''))}</a>`;
      const i = season.order.findIndex((l) => l.id === id);
      try { preview = lessonBody(L, { G, chip, lean, number: i + 1, dateLabel: new Date(e.date + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' }), unitTitle: season.units.find((u) => u.id === entry.unit).title, objectives: entry.objectives || [], aliases: (k) => curriculumByKey.get(k)?.aliases || [] }) + lessonAnswer(L, G, lean); }
      catch (err) { preview = `<p class="problems">The draft could not be rendered: ${esc(err.message)}</p>`; }
    }
    const canApprove = e.status === 'checked';
    const canPublish = e.status === 'approved' && e.date <= today();
    return shell(entry.title, `<div class="crumbs"><a href="/">Board</a> / No. ${season.order.findIndex((x) => x.id === id) + 1}</div>
<div class="kicker">No. ${season.order.findIndex((x) => x.id === id) + 1} · ${fmt(e.date)} · ${esc(STAGE_LABEL[e.status])}</div>
<h1 class="title" style="font-size:36px">${esc(entry.title)}</h1>
${flash ? `<div class="flash">${esc(flash)}</div>` : ''}
<div class="cols"><div>${L ? `<div class="paper lesson"><article>${preview}</article></div>` : `<div class="preview"><p class="dek">No draft yet. The writer drafts lessons within three days of their date (<code>press.mjs run</code>), or write one by hand at <code>kb/issues/drafts/${id}.json</code>.</p></div>`}</div>
<aside class="facts"><dl>
<dt>Actions</dt><dd style="display:flex;flex-direction:column;gap:8px;align-items:flex-start">
${L ? `<a class="btn secondary" href="/preview/${id}" style="text-decoration:none">Reader preview ↗</a>` : ''}
${form(`/approve/${id}`, 'Approve', { disabled: !canApprove })}
${form(`/check/${id}`, 'Re-run the check', { cls: 'secondary', disabled: !L || e.status === 'published' })}
${canPublish ? form('/publish', 'Publish now') : ''}
</dd>
${e.status !== 'published' && L ? `<dt>Send back to the writer</dt><dd><form method="post" action="/return/${id}"><input type="hidden" name="token" value="${TOKEN}"><textarea name="note" placeholder="What should change? The writer reads this on its next draft."></textarea><div style="margin-top:8px"><button class="secondary">Send back</button></div></form></dd>` : ''}
<dt>Fact-check and copy desk</dt><dd>${!check ? '<span class="muted">No draft</span>' : check.ok ? '<span class="ok">✓ All checks pass</span>' : `<ul class="problems">${check.problems.map((p) => `<li>${esc(p)}</li>`).join('')}</ul>`}</dd>
<dt>Brief</dt><dd class="small"><em>${esc(entry.question)}</em><br>New words: ${entry.terms.map((k) => esc(curriculumByKey.get(k)?.term || k)).join(', ') || 'none'}<br>Lean: ${esc(entry.lean || '—')}<br>Anchors: ${entry.anchors.map((a) => `<code>${esc(a.split('.').pop())}</code>`).join(' ')}</dd>
<dt>History</dt><dd class="hist">${(e.history || []).slice().reverse().map((h) => `<div>${esc(new Date(h.at).toLocaleString('en-GB', { dateStyle: 'short', timeStyle: 'short' }))} · <strong>${esc(h.status)}</strong> · ${esc(h.by)}${h.note ? `<br><em>${esc(h.note)}</em>` : ''}</div>`).join('')}</dd>
${L?.writer ? `<dt>Written by</dt><dd class="small">${esc(L.writer)}</dd>` : ''}
</dl></aside></div>`);
  }

  /** The draft exactly as readers will see it: the published stylesheet and the chapter layout. */
  function readerPreview(id) {
    const { season, sch } = state();
    const entry = season.byId.get(id), e = sch.lessons[id], L = draftOf(KB, id);
    if (!entry || !e || !L) return null;
    const prev = new Date(Date.parse(e.date + 'T12:00:00Z') - 864e5).toISOString().slice(0, 10);
    const glossary = new Map(publishedUpTo(KB, season, sch, prev).flatMap((p) => (p.terms || []).map((t) => [t.key, { ...t }])));
    const used = new Set((L.terms || []).map((t) => t.key));
    const G = (txt) => linkTerms(txt || '', termPatterns(glossary, curriculumByKey), (k) => `/site/glossary/${k}.html`, used);
    const chip = (n) => `<a class="decl" href="/site/decl/${declSlug(n)}.html"><span class="ok">✓</span>${esc(n.replace(/^TDLean\./, ''))}</a>`;
    const i = season.order.findIndex((l) => l.id === id);
    const day = new Date(e.date + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' });
    const unit = season.units.find((u) => u.id === entry.unit).title;
    return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Reader preview · ${esc(L.title)}</title><link rel="stylesheet" href="/site/assets/kb.css">
<style>.preview-bar{position:sticky;top:0;z-index:9;background:#141413;color:#f6f5f1;font:600 12px/1 Inter,system-ui,sans-serif;letter-spacing:.06em;text-transform:uppercase;padding:10px 20px;display:flex;justify-content:space-between}.preview-bar a{color:#f6f5f1}</style></head><body>
<div class="preview-bar"><span>Reader preview · No. ${i + 1} · not yet published (${esc(e.status)})</span><a href="/lesson/${id}">Back to the board</a></div>
<header class="rmast"><div class="rbar"><span>${esc(day)}</span></div><span class="nameplate">10 min <em>math</em></span><div class="tagline">A small piece of mathematics every day, checked by a computer</div><nav class="rnav"><a class="on">Today</a><a>All issues</a><a>Words</a><a>The library</a></nav></header>
<main><article class="chapter"><header class="ch-head"><div class="ch-no">${i + 1}</div><div class="kicker">No. ${i + 1} · ${esc(day)} · ${esc(unit)}</div><h1 class="l-title">${esc(L.title)}</h1><p class="l-question">${esc(L.question)}</p><hr class="ch-rule"></header>
${lessonBody(L, { G, chip, lean, number: i + 1, dateLabel: day, unitTitle: '', showHead: false, objectives: entry.objectives || [], aliases: (k) => curriculumByKey.get(k)?.aliases || [], answers: `<details class="l-reveal"><summary>Show the answers</summary>${lessonAnswer(L, G, lean)}</details>` })}</article></main></body></html>`;
  }

  function rebuild() {
    building = 'Rebuilding the site…';
    const p = spawn('node', [path.join(KB, 'tools', 'build.mjs'), `--date=${today()}`], { stdio: 'ignore' });
    p.on('exit', (code) => { building = code === 0 ? `Site rebuilt ${new Date().toLocaleTimeString('en-GB')}` : 'Site build failed; run build.mjs to see why'; });
  }

  const readBody = (req) => new Promise((res) => { let b = ''; req.on('data', (c) => { b += c; if (b.length > 1e5) req.destroy(); }); req.on('end', () => res(new URLSearchParams(b))); });
  const send = (res, code, body, type = 'text/html; charset=utf-8') => { res.writeHead(code, { 'content-type': type, 'cache-control': 'no-store' }); res.end(body); };
  const redirect = (res, to) => { res.writeHead(303, { location: to }); res.end(); };
  const flashes = new Map(); // one-shot messages keyed by path
  const MIME = { '.html': 'text/html; charset=utf-8', '.css': 'text/css', '.js': 'text/javascript', '.woff2': 'font/woff2', '.json': 'application/json', '.svg': 'image/svg+xml' };

  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url, 'http://127.0.0.1');
    try {
      if (req.method === 'GET' && url.pathname === '/') { const f = flashes.get('/'); flashes.delete('/'); return send(res, 200, boardPage(f)); }
      if (req.method === 'GET' && url.pathname.startsWith('/lesson/')) {
        const id = url.pathname.split('/')[2]; const f = flashes.get(url.pathname); flashes.delete(url.pathname);
        const html = lessonPage(id, f); return html ? send(res, 200, html) : send(res, 404, 'Unknown lesson');
      }
      if (req.method === 'GET' && url.pathname.startsWith('/preview/')) {
        const html = readerPreview(url.pathname.split('/')[2]); return html ? send(res, 200, html) : send(res, 404, 'No draft to preview');
      }
      if (req.method === 'GET' && url.pathname.startsWith('/site/')) {
        const file = path.resolve(SITE, '.' + decodeURIComponent(url.pathname.slice(5)));
        if (!file.startsWith(SITE + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) return send(res, 404, 'Not found', 'text/plain');
        return send(res, 200, fs.readFileSync(file), MIME[path.extname(file)] || 'application/octet-stream');
      }
      if (req.method === 'POST') {
        const body = await readBody(req);
        if (body.get('token') !== TOKEN) return send(res, 403, 'Bad token: reload the board.', 'text/plain');
        const [, action, id] = url.pathname.split('/');
        const { season, sch } = state();
        const back = id ? `/lesson/${id}` : '/';
        if (action === 'approve') {
          if (sch.lessons[id]?.status !== 'checked') flashes.set(back, 'Only lessons that pass the check can be approved.');
          else { setStage(sch, id, 'approved', 'editor (board)'); saveSchedule(KB, sch); flashes.set(back, `Approved. It will go out on ${fmt(sch.lessons[id].date)} when you publish.`); }
        } else if (action === 'return') {
          const note = (body.get('note') || '').trim();
          if (!note) flashes.set(back, 'Write a note so the writer knows what to change.');
          else { setStage(sch, id, 'drafted', 'editor (board)', note); saveSchedule(KB, sch); flashes.set(back, 'Sent back to the writer with your note.'); }
        } else if (action === 'check') {
          const r = checkDraft(KB, ix, season, sch, id);
          if (r.ok && ['commissioned', 'drafted'].includes(sch.lessons[id].status)) { setStage(sch, id, 'checked', 'fact-checker'); saveSchedule(KB, sch); }
          flashes.set(back, r.ok ? 'All checks pass.' : `${r.problems.length} problems: see the list.`);
        } else if (action === 'publish') {
          const out = publishDue(KB, ix, season, sch, today());
          flashes.set(back, out.join('\n') || 'Nothing to publish.');
          if (out.some((l) => /published/.test(l))) rebuild();
        } else return send(res, 404, 'Unknown action', 'text/plain');
        return redirect(res, back);
      }
      send(res, 404, 'Not found', 'text/plain');
    } catch (err) {
      send(res, 500, `<pre>${esc(err.stack || err.message)}</pre>`);
    }
  });
  server.listen(port, '127.0.0.1', () => console.log(`Editorial board: http://127.0.0.1:${port}/  (Ctrl-C to stop)`));
  await new Promise(() => {});
}
