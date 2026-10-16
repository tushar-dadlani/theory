// The render model: everything a renderer needs for one date, decided here and nowhere else.
// Sources: the web (lib/web.mjs), the queue (lib/gaps.mjs), kb records, the day's progress, and
// the editor agent's editorial. Trust is verified here; renderers only read.
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import matter from 'gray-matter';
import { computeWeb, snapshot } from './web.mjs';
import { computeGaps } from './gaps.mjs';
import { loadMemory, loadCurriculum, checkEditorial } from './editorial.mjs';
import { loadSeason, loadSchedule, publishedUpTo } from './press.mjs';

export class VerificationError extends Error {}

function loadRecords(root, dir) {
  if (!fs.existsSync(dir)) return [];
  const files = [];
  const walk = (d) => fs.readdirSync(d, { withFileTypes: true }).forEach((e) => (e.isDirectory() ? walk(path.join(d, e.name)) : e.name.endsWith('.md') && files.push(path.join(d, e.name))));
  walk(dir);
  return files.sort().map((f) => {
    const { data, content } = matter(fs.readFileSync(f, 'utf8'));
    return { ...data, body: content, file: path.relative(root, f), slug: path.basename(f, '.md'), date: path.basename(path.dirname(f)) };
  });
}

export function buildModel({ root, date, strict = false, warn = console.error }) {
  const KB = path.join(root, 'kb');
  const git = (...a) => { try { return execFileSync('git', a, { cwd: root, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }).trim(); } catch { return ''; } };
  const web = computeWeb(root);
  const ix = web.ix;
  const gaps = computeGaps(web);
  const usedBy = (n) => ix.usedByCount.get(n) || 0;

  // ── Records, verified against the index ──
  const discoveries = loadRecords(root, path.join(KB, 'discoveries'));
  const attempts = loadRecords(root, path.join(KB, 'attempts'));
  const errors = [];
  for (const r of [...discoveries, ...attempts]) {
    r.declViews = [];
    for (const n of r.decls || []) {
      const d = ix.byName.get(n);
      if (!d) { errors.push(`${r.file}: ${n} is not in mcp/index.json`); continue; }
      if (r.trust && d.trust !== r.trust) errors.push(`${r.file}: claims ${r.trust} but ${n} is ${d.trust}`);
      r.declViews.push(d);
    }
    if (!r.sample && !r.trust) errors.push(`${r.file}: missing trust`);
    const first = r.declViews[0];
    r.introduced = first ? git('log', '--diff-filter=A', '--format=%h %s', '-1', '--', first.file) : '';
    r.opened = [...new Set(r.declViews.flatMap((d) => d.used_by || []))]
      .filter((n) => !(r.decls || []).includes(n)).map((n) => ix.byName.get(n)).filter((d) => d && d.kind === 'theorem')
      .sort((a, b) => usedBy(b.name) - usedBy(a.name)).slice(0, 5);
  }
  if (errors.length) throw new VerificationError('Trust verification failed:\n  ' + errors.join('\n  '));

  // ── Snapshot and diff ──
  const snap = snapshot(web, date);
  snap.bridge_ids = web.bridges.map((b) => b.id).sort();
  const webDir = path.join(KB, 'web');
  fs.mkdirSync(webDir, { recursive: true });
  const prevFile = fs.readdirSync(webDir).filter((f) => /^\d{4}-\d\d-\d\d\.json$/.test(f) && f < `${date}.json`).sort().pop();
  const prev = prevFile ? JSON.parse(fs.readFileSync(path.join(webDir, prevFile), 'utf8')) : null;
  let fresh, diffNote;
  if (prev) {
    const had = new Set(prev.bridge_ids);
    fresh = web.bridges.filter((b) => !had.has(b.id));
    diffNote = `since the issue of ${prev.date}`;
  } else {
    fresh = web.bridges.filter((b) => b.wave === snap.latest_wave);
    diffNote = `porting wave ${snap.latest_wave}`;
  }
  const issueNo = fs.readdirSync(webDir).filter((f) => /^\d{4}-\d\d-\d\d\.json$/.test(f) && f < `${date}.json`).length;

  const reachOf = (b) => b.decls.reduce((s, d) => s + usedBy(d.name), 0);
  // The bridge of the day: claimed by a concept, exact, short on both sides, then most used.
  const legibility = (b) => (b.concepts.length ? 4 : 0) + (b.status === 'exact' ? 2 : b.status === 'cond' ? 1 : 0)
    + (b.coq.length + b.mathlib.length < 90 ? 2 : 0) + Math.log2(1 + reachOf(b)) / 2;
  const freshRanked = [...fresh].sort((a, b) => legibility(b) - legibility(a));

  // ── Editorial (the editor agent's), re-verified with the same rules its gate used ──
  const memory = loadMemory(KB, date);
  const curriculum = loadCurriculum(KB);
  let editorial = null;
  const edPath = path.join(KB, 'newsletter', `${date}.editorial.json`);
  const progPath = path.join(KB, 'progress', `${date}.json`);
  const progress = fs.existsSync(progPath) ? JSON.parse(fs.readFileSync(progPath, 'utf8')) : null;
  if (fs.existsSync(edPath)) {
    const ed = JSON.parse(fs.readFileSync(edPath, 'utf8'));
    const bad = checkEditorial(ed, { ix, commits: new Set((progress?.commits || []).map((c) => c.hash)), memory, curriculum });
    if (bad.length) {
      const msg = `Editorial ${path.relative(root, edPath)} failed verification:\n  ` + bad.join('\n  ');
      if (strict) throw new VerificationError(msg);
      warn(msg);
    } else {
      editorial = { ...ed, commitInfo: Object.fromEntries((progress?.commits || []).map((c) => [c.hash, c])) };
    }
  }
  // The course: the season, its calendar, and the lessons published up to today.
  const season = loadSeason(KB);
  const schedule = loadSchedule(KB);
  const lessons = publishedUpTo(KB, season, schedule, date);
  const todayLesson = lessons.find((l) => l.date === date) || null;
  const lessonNumber = (id) => season.order.findIndex((l) => l.id === id) + 1;
  // The glossary: every word defined in a published lesson; and which lesson teaches each anchor theorem.
  const glossary = new Map();
  for (const l of lessons) for (const t of l.terms || []) glossary.set(t.key, { ...t, date: l.date, lesson: l.id });
  const featured = new Map();
  for (const l of lessons) if (l.lean?.real_thing?.decl) featured.set(l.lean.real_thing.decl, { id: l.id, date: l.date, title: l.title });
  const curriculumByKey = new Map(curriculum.terms.map((t) => [t.key, t]));
  // Which lesson will define each word (for the path page).
  const termLesson = new Map();
  for (const l of season.order) for (const k of l.terms) termLesson.set(k, { id: l.id, date: schedule.lessons[l.id]?.date, title: l.title });

  return {
    date, root, web, ix, gaps, snap, prev, fresh, freshRanked, diffNote, issueNo,
    bridgeOfDay: freshRanked[0] || null,
    obstructions: web.bridges.filter((b) => b.status === 'one-way'),
    discoveries, attempts, editorial, progress, memory, curriculum, curriculumByKey, glossary, featured,
    season, schedule, lessons, todayLesson, lessonNumber, termLesson,
    conceptByKey: new Map(web.concepts.map((c) => [c.key, c])),
    bridgeById: new Map(web.bridges.map((b) => [b.id, b])),
    reachOf, usedBy,
  };
}

/** Persist the day's snapshot and queue (the engine's outputs that later days diff against). */
export function persist(model) {
  const KB = path.join(model.root, 'kb');
  fs.writeFileSync(path.join(KB, 'web', `${model.date}.json`), JSON.stringify(model.snap, null, 2) + '\n');
  fs.writeFileSync(path.join(KB, 'queue.json'), JSON.stringify({ computed: model.date, note: 'Targets computed from gaps in the web. Not yet attempted.', targets: model.gaps }, null, 2) + '\n');
}
