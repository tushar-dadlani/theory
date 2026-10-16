// The press: the season list, the editorial calendar, the stage workflow, and the lesson checks
// (fact-checker + copy desk). Shared by press.mjs (the managing editor's CLI), writer.ts (the writer
// agent's submit tool) and the site build.
//
// Stages, in order:  commissioned → drafted → checked → approved → published
//   commissioned  in the season list, with a date on the calendar
//   drafted       the writer has produced kb/issues/drafts/<id>.json
//   checked       the draft passed checkLesson (citations, decoding, arithmetic, plain language, length)
//   approved      an editor signed it off (press approve, or --auto-approve)
//   published     copied to kb/issues/lessons/<id>.json on its date; never edited afterwards
import fs from 'node:fs';
import path from 'node:path';
import { checkComputations } from './evaluate.mjs';
import { plainProblems, unbackedNumbers, titleSimilarity } from './editorial.mjs';
import { checkLean } from './leancheck.mjs';

export const STAGES = ['commissioned', 'drafted', 'checked', 'approved', 'published'];
export const MIN_WORDS = 750, MAX_WORDS = 1900; // about ten minutes, exercises and the Lean tutorial included

export function paths(kbDir) {
  const c = path.join(kbDir, 'issues');
  return { course: c, season: path.join(c, 'season-1.json'), schedule: path.join(c, 'schedule.json'), drafts: path.join(c, 'drafts'), lessons: path.join(c, 'lessons') };
}

export function loadSeason(kbDir) {
  const s = JSON.parse(fs.readFileSync(paths(kbDir).season, 'utf8'));
  const order = [];
  for (const u of s.units) for (const l of u.lessons) order.push({ ...l, unit: u.id, unitTitle: u.title });
  return { ...s, order, byId: new Map(order.map((l) => [l.id, l])) };
}

export function loadSchedule(kbDir) {
  const p = paths(kbDir).schedule;
  return fs.existsSync(p) ? JSON.parse(fs.readFileSync(p, 'utf8')) : { start: null, cadence: 'daily', lessons: {} };
}
export function saveSchedule(kbDir, sch) {
  fs.writeFileSync(paths(kbDir).schedule, JSON.stringify(sch, null, 2) + '\n');
}
export function setStage(sch, id, status, by, note = '') {
  const e = sch.lessons[id] || (sch.lessons[id] = { status: 'commissioned', history: [] });
  if (STAGES.indexOf(status) < 0) throw new Error(`unknown stage ${status}`);
  if (e.status === 'published' && status !== 'published') throw new Error(`${id} is published; published lessons are never changed`);
  e.status = status;
  e.history.push({ at: new Date().toISOString(), status, by, ...(note ? { note } : {}) });
}

const addDays = (d, n) => new Date(Date.parse(d + 'T12:00:00Z') + n * 864e5).toISOString().slice(0, 10);
const isWeekend = (d) => [0, 6].includes(new Date(d + 'T12:00:00Z').getUTCDay());

/** Give every lesson a date from `start`, in list order, keeping published lessons where they are. */
export function planCalendar(season, sch, start, cadence = sch.cadence || 'daily') {
  sch.start = start; sch.cadence = cadence;
  let d = start;
  const step = () => { d = addDays(d, 1); while (cadence === 'weekdays' && isWeekend(d)) d = addDays(d, 1); };
  while (cadence === 'weekdays' && isWeekend(d)) d = addDays(d, 1);
  for (const l of season.order) {
    const e = sch.lessons[l.id];
    if (e?.status === 'published') { if (e.date >= d) { d = e.date; step(); } continue; }
    sch.lessons[l.id] = { ...(e || { status: 'commissioned', history: [{ at: new Date().toISOString(), status: 'commissioned', by: 'managing editor' }] }), date: d };
    step();
  }
  return sch;
}

export function readJson(p) { return fs.existsSync(p) ? JSON.parse(fs.readFileSync(p, 'utf8')) : null; }
export const draftOf = (kbDir, id) => readJson(path.join(paths(kbDir).drafts, `${id}.json`));
export const lessonOf = (kbDir, id) => readJson(path.join(paths(kbDir).lessons, `${id}.json`));

/** Published lessons up to (and including) `date`, in calendar order. */
export function publishedUpTo(kbDir, season, sch, date) {
  return season.order
    .filter((l) => sch.lessons[l.id]?.status === 'published' && sch.lessons[l.id].date <= date)
    .map((l) => ({ ...lessonOf(kbDir, l.id), date: sch.lessons[l.id].date, entry: l }))
    .filter((x) => x.id);
}

// ── The checks ──
const norm = (s) => String(s).replace(/TDLean\./g, '').replace(/\s+/g, '');
const words = (s) => (String(s || '').match(/[\p{L}\p{N}]+/gu) || []).length;

/** Every reader-facing text in a lesson, with a label for messages. */
export function lessonTexts(L) {
  const t = [['recap', L.recap], ['question', L.question]];
  (L.sections || []).forEach((s, i) => t.push([`sections[${i}]`, s.body]));
  t.push(['worked_example.setup', L.worked_example?.setup]);
  (L.worked_example?.steps || []).forEach((s, i) => t.push([`worked_example.steps[${i}]`, s]));
  const lean = L.lean || {};
  t.push(['lean.intro', lean.intro]);
  (lean.steps || []).forEach((s, i) => t.push([`lean.steps[${i}].explain`, s.explain]));
  (lean.new || []).forEach((w, i) => t.push([`lean.new[${i}].meaning`, w.meaning]));
  t.push(['lean.real_thing.intro', lean.real_thing?.intro], ['lean.real_thing.why_trust', lean.real_thing?.why_trust]);
  (lean.real_thing?.decode || []).forEach((d, i) => t.push([`lean.real_thing.decode[${i}].reading`, d.reading]));
  t.push(['lean.your_turn.task', lean.your_turn?.task], ['lean.your_turn.hint', lean.your_turn?.hint]);
  t.push(['exercise.question', L.exercise?.question], ['exercise.hint', L.exercise?.hint], ['exercise.answer', L.exercise?.answer]);
  (L.terms || []).forEach((w, i) => { t.push([`terms[${i}].definition`, w.definition], [`terms[${i}].example`, w.example]); });
  t.push(['next', L.next]);
  return t.filter(([, v]) => v != null);
}

/**
 * Check a lesson draft against its list entry, the index and the published season so far.
 * ctx: {ix, season, published: [lessons before this one], glossaryKeys: Set (defined before), root (compiles the Lean)}
 */
/** @param {any} L @param {{ ix: any, season: any, published: any[], glossaryKeys: Set<string>, root?: string | null }} ctx */
export function checkLesson(L, { ix, season, published, glossaryKeys, root = null }) {
  const leanWordsBefore = new Set(published.flatMap((p) => (p.lean?.new || []).map((w) => w.token)));
  const P = [];
  const entry = season.byId.get(L.id);
  if (!entry) return [`${L.id}: not in the season list`];

  // Commissioned shape
  const want = new Set(entry.terms), got = new Set((L.terms || []).map((t) => t.key));
  for (const k of want) if (!got.has(k)) P.push(`terms: the list commissions "${k}" for this lesson; define it`);
  for (const k of got) {
    if (!want.has(k)) P.push(`terms: "${k}" is not commissioned for ${L.id}; use words already defined, or explain it inline without making it a glossary term`);
    if (glossaryKeys.has(k)) P.push(`terms: "${k}" was defined in an earlier lesson; link to it instead`);
  }
  if (!(L.sections || []).length) P.push('sections: give the idea in 2–4 short sections');

  // The Lean tutorial: the commissioned idea in small steps that compile, Lean words taught once,
  // the library's real theorem decoded piece by piece, and a Lean exercise whose solution compiles.
  const lean = L.lean || {};
  if (!lean.steps || lean.steps.length < 2) P.push('lean.steps: teach the idea in 2–5 small steps, each with an explanation and code');
  if (lean.steps?.length > 5) P.push('lean.steps: at most 5 steps');
  for (const [i, st] of (lean.steps || []).entries()) if (!st.code || !st.explain) P.push(`lean.steps[${i}]: needs both explain and code`);
  if (!lean.new?.length) P.push('lean.new: list the Lean words or symbols this tutorial introduces');
  for (const w of lean.new || []) if (leanWordsBefore.has(w.token)) P.push(`lean.new: "${w.token}" was taught in an earlier issue; use it without re-teaching`);
  const rt = lean.real_thing || {};
  if (!entry.anchors.includes(rt.decl)) P.push(`lean.real_thing.decl: use one of the issue's anchors: ${entry.anchors.join(', ')}`);
  const d = ix.byName.get(rt.decl);
  if (!d) P.push(`lean.real_thing.decl: ${rt.decl} is not in the index`);
  else {
    if (d.trust !== 'kernel-checked') P.push(`lean.real_thing.decl: ${rt.decl} is ${d.trust}`);
    const joined = norm((rt.decode || []).map((x) => x.code).join(''));
    if (joined !== norm(d.type)) P.push(`lean.real_thing.decode: the code pieces, joined, must be exactly the statement of ${rt.decl} (TDLean. prefixes and spacing may differ). Statement: ${d.type.replace(/\s+/g, ' ')}`);
    if ((rt.decode || []).length < 2) P.push('lean.real_thing.decode: split the statement into at least two pieces, each with its reading');
  }
  if (!lean.your_turn?.solution) P.push('lean.your_turn.solution: give a solution in Lean');
  if (root && d && lean.steps?.length) {
    const imports = [...new Set([d.module, ...(L.cites || []).map((n) => ix.byName.get(n)?.module).filter(Boolean)])];
    const blocks = [...lean.steps.map((st, i) => ({ label: `lean.steps[${i}]`, code: st.code, expect: st.lean_says })), { label: 'lean.your_turn.solution', code: lean.your_turn?.solution || '' }];
    const r = checkLean(root, { imports, blocks }, { cacheFile: path.join(root, 'kb', 'issues', '.leancheck-cache.json') });
    P.push(...r.problems);
  }
  for (const n of L.cites || []) {
    const c = ix.byName.get(n);
    if (!c) P.push(`cites: ${n} is not in the index`);
    else if (c.trust !== 'kernel-checked') P.push(`cites: ${n} is ${c.trust}`);
  }

  // Copy desk: plain language everywhere a reader looks.
  for (const [where, text] of lessonTexts(L)) P.push(...plainProblems(text, where));

  // Fact-checker: every computation holds, and every number of 10 or more is backed by one.
  const allChecks = [...(L.checks || []), ...(L.worked_example?.checks || []), ...(L.exercise?.checks || []), ...(L.terms || []).flatMap((t) => t.checks || [])];
  P.push(...checkComputations(allChecks, 'checks'));
  if (!L.worked_example?.checks?.length) P.push('worked_example.checks: back the example\'s numbers');
  if (!L.exercise?.checks?.length) P.push('exercise.checks: back the answer');
  P.push(...unbackedNumbers(lessonTexts(L).filter(([w]) => !/decode|lean\.new/.test(w)).map(([, v]) => v), allChecks, 'numbers'));

  // Length: about ten minutes.
  const n = lessonTexts(L).reduce((s, [, v]) => s + words(v), 0);
  if (n < MIN_WORDS) P.push(`length: ${n} words; a ten-minute issue needs at least ${MIN_WORDS}`);
  if (n > MAX_WORDS) P.push(`length: ${n} words; keep it under ${MAX_WORDS}`);

  // No repeats across the season.
  for (const p of published) {
    if (p.exercise && titleSimilarity(L.exercise?.question || '', p.exercise.question) > 0.6) P.push(`exercise: too close to the exercise in ${p.id}`);
    if (p.worked_example && titleSimilarity(L.worked_example?.setup || '', p.worked_example.setup) > 0.7) P.push(`worked_example: too close to the example in ${p.id}`);
  }
  return P;
}

// ── Operations shared by the CLI (press.mjs) and the editorial board ──
const addDaysP = (d, n) => new Date(Date.parse(d + 'T12:00:00Z') + n * 864e5).toISOString().slice(0, 10);

/** Fact-check + copy desk on a lesson's draft, in the context of its date. */
export function checkDraft(kbDir, ix, season, sch, id) {
  const L = draftOf(kbDir, id);
  if (!L) return { ok: false, problems: [`no draft for ${id} (kb/issues/drafts/${id}.json)`] };
  const e = sch.lessons[id];
  const published = publishedUpTo(kbDir, season, sch, addDaysP(e.date, -1));
  const glossaryKeys = new Set(published.flatMap((p) => (p.terms || []).map((t) => t.key)));
  const problems = checkLesson(L, { ix, season, published, glossaryKeys, root: path.resolve(kbDir, '..') });
  for (const b of season.byId.get(id).builds_on) {
    const be = sch.lessons[b];
    if (!be || be.date >= e.date) problems.push(`calendar: ${id} builds on ${b}, which is not scheduled before it`);
  }
  return { ok: problems.length === 0, problems };
}

/** The latest editor's note on a lesson (from "send back"), for the writer's next draft. */
export function editorNotes(sch, id) {
  return (sch.lessons[id]?.history || []).filter((h) => h.note && /^editor/.test(h.by)).map((h) => ({ at: h.at, by: h.by, note: h.note }));
}

/** Publish every approved lesson dated on or before `date` (re-checked first). Returns log lines. */
export function publishDue(kbDir, ix, season, sch, date, { autoApprove = false } = {}) {
  const P = paths(kbDir), out = [];
  for (const l of season.order) {
    const e = sch.lessons[l.id];
    if (!e || e.status === 'published' || e.date > date) continue;
    if (e.status === 'checked' && autoApprove) setStage(sch, l.id, 'approved', 'auto-approve');
    if (e.status !== 'approved') { out.push(`${l.id} (${e.date}) is ${e.status}, not approved: held`); continue; }
    const r = checkDraft(kbDir, ix, season, sch, l.id);
    if (!r.ok) { setStage(sch, l.id, 'drafted', 'press', 'failed the final check: ' + r.problems.join('; ')); out.push(`${l.id}: failed the final check, held`); continue; }
    fs.copyFileSync(path.join(P.drafts, `${l.id}.json`), path.join(P.lessons, `${l.id}.json`)); // the draft stays, for the record
    setStage(sch, l.id, 'published', 'press');
    out.push(`${l.id} published (${e.date}): ${l.title}`);
  }
  saveSchedule(kbDir, sch);
  return out;
}
