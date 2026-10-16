// Editorial rules shared by the editor agent's gate (editor.ts) and the build's re-check (model.mjs):
// memory of past issues, the beginner curriculum, Theorem-of-the-day candidates, and the checks.
import fs from 'node:fs';
import path from 'node:path';
import { checkComputations } from './evaluate.mjs';

export const RECENT_ISSUES = 30;

/** Past accepted editorials (dates before `date`), oldest first. */
export function loadMemory(kbDir, date) {
  const dir = path.join(kbDir, 'newsletter');
  const files = fs.existsSync(dir) ? fs.readdirSync(dir).filter((f) => /^\d{4}-\d\d-\d\d\.editorial\.json$/.test(f) && f.slice(0, 10) < date).sort() : [];
  const issues = files.map((f) => JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8')));
  const featuredDecls = new Map(); // decl → date featured as Theorem of the day
  const definedTerms = new Map(); // curriculum key → {term, definition, example, date}
  for (const e of issues) {
    if (e.theorem_of_the_day?.decl) featuredDecls.set(e.theorem_of_the_day.decl, e.date);
    if (e.word_of_the_day?.key) definedTerms.set(e.word_of_the_day.key, { ...e.word_of_the_day, date: e.date });
  }
  const recent = issues.slice(-RECENT_ISSUES);
  return {
    issues,
    featuredDecls,
    definedTerms,
    recentTitles: recent.flatMap((e) => [e.headline?.title, ...(e.stories || []).map((s) => s.title), e.theorem_of_the_day?.title].filter(Boolean).map((t) => ({ t, date: e.date }))),
    recentPuzzles: recent.map((e) => e.try_it?.question).filter(Boolean),
  };
}

export function loadCurriculum(kbDir) {
  return JSON.parse(fs.readFileSync(path.join(kbDir, 'curriculum.json'), 'utf8'));
}

/** Terms whose prerequisites are all defined and which are not yet defined, in curriculum order. */
export function availableTerms(curriculum, definedKeys) {
  const has = (k) => definedKeys.has(k);
  return curriculum.terms.filter((t) => !has(t.key) && t.prereqs.every(has));
}

// ── Theorem of the day ──
const ELEMENTARY = /ℕ|ℤ|Nat\.|Int\.|∣|%|ZMod|Prime|Finset\.range|gcd|Matrix|≡/;
const ADVANCED = /MeasureTheory|Filter|nhds|deriv|∫|HasSum|Tendsto|Complex\.|riemannZeta|zetaCont|cpow|Real\.log|ContinuousAt|IsOpen/;
const hash = (s) => { let h = 2166136261; for (const c of s) h = Math.imul(h ^ c.codePointAt(0), 16777619); return (h >>> 0) / 4294967296; };

/** Theorems a beginner can be walked through: short, documented, elementary first, never featured before.
 *  The date seeds a small jitter so the list changes from day to day. */
export function theoremCandidates(ix, memory, date, n = 12) {
  const out = [];
  for (const d of ix.decls) {
    if (d.kind !== 'theorem' || d.trust !== 'kernel-checked' || memory.featuredDecls.has(d.name)) continue;
    const doc = (d.doc || '').replace(/^ORACLE[^:]*:\s*\S+\.v\s*:\s*[^.]*\.\s*/, '').trim();
    if (doc.length < 25 || d.type.length > 220 || /^ORACLE \(definition\)/.test(d.doc || '')) continue;
    if (/\._|_aux|_lemma\d|\.proof_\d|match_\d|\.eq_\d/.test(d.name)) continue;
    let score = 0;
    if (ELEMENTARY.test(d.type)) score += 3;
    if (ADVANCED.test(d.type)) score -= 4;
    if (/^TDLean\.(NumberTheory|Symbols|Core|Omega|Inference)\./.test(d.name)) score += 2;
    if (/_false$/.test(d.name)) score += 1; // refutations make good stories
    score += Math.min(3, Math.log2(1 + (ix.usedByCount.get(d.name) || 0)) / 2);
    score += Math.min(1.5, doc.length / 120);
    score += hash(date + d.name) * 2.5;
    out.push({ name: d.name, score, doc: doc.slice(0, 240), type: d.type, used_by: ix.usedByCount.get(d.name) || 0 });
  }
  return out.sort((a, b) => b.score - a.score).slice(0, n);
}

// ── Checks ──
const words = (s) => String(s).toLowerCase().match(/[a-zα-ω0-9]+/g) || [];
const STOP = new Set('the a an of and to in for on is are now no with from by as at its it that this be not or new'.split(' '));
const contentWords = (s) => new Set(words(s).filter((w) => w.length > 2 && !STOP.has(w)));
export function titleSimilarity(a, b) {
  const A = contentWords(a), B = contentWords(b);
  if (!A.size || !B.size) return 0;
  let i = 0; for (const w of A) if (B.has(w)) i++;
  return i / (A.size + B.size - i);
}

/** Plain-language rules for beginner-facing text: no Lean names or code, short sentences. */
export function plainProblems(text, where) {
  const problems = [];
  const s = String(text || '');
  if (!s.trim()) return [`${where}: empty`];
  if (/`/.test(s)) problems.push(`${where}: no code or Lean names in plain text (put them in cites or detail)`);
  const ident = s.match(/\b[A-Za-z]+_[A-Za-z0-9_]+\b|\b[A-Z][A-Za-z]+\.[a-z][A-Za-z_]+\b/);
  if (ident) problems.push(`${where}: "${ident[0]}" looks like a Lean name; say it in words`);
  if (/\\[a-z]+|\^\{|_\{/.test(s)) problems.push(`${where}: TeX found; write maths in Unicode`);
  const sentences = s.split(/(?<=[.!?])\s+/).map((x) => x.trim()).filter(Boolean);
  const lens = sentences.map((x) => words(x).length);
  const avg = lens.reduce((a, b) => a + b, 0) / Math.max(1, lens.length);
  if (avg > 22) problems.push(`${where}: sentences average ${avg.toFixed(0)} words; keep them under 22 for beginners`);
  const longest = Math.max(0, ...lens);
  if (longest > 38) problems.push(`${where}: one sentence has ${longest} words; split it`);
  return problems;
}

/** Numbers in checked text must be backed: every integer ≥ 10 that the text states has to appear in
 *  one of the item's checks, as an expected value or inside an expression. Catches typed-in arithmetic. */
export function unbackedNumbers(texts, checks, where) {
  const backed = new Set();
  for (const c of checks || []) {
    backed.add(String(c.expected).replace(/,/g, '').trim());
    for (const m of String(c.expression).matchAll(/\d+/g)) backed.add(m[0]);
  }
  const problems = [];
  // The series' own name is not a claim: "10 min math" needs no check.
  for (const t of texts) for (const m of String(t || '').replace(/10 min math/gi, '').matchAll(/\d{1,3}(?:,\d{3})+|\d+/g)) {
    const n = m[0].replace(/,/g, '');
    if (Number(n) >= 10 && !backed.has(n)) problems.push(`${where}: the number ${m[0]} is not backed by a check; add {expression, expected} for it`);
  }
  return [...new Set(problems)];
}

/**
 * Check an editorial. ctx: {ix, commits: Set<hash>, memory, curriculum}. Returns a list of problems.
 * Used verbatim by the agent's submit_issue tool and by the build.
 */
export function checkEditorial(ed, { ix, commits, memory, curriculum }) {
  const P = [];
  const cite = (where, n) => {
    const d = ix.byName.get(n);
    if (!d) P.push(`${where}: ${n} is not in the index`);
    else if (d.trust !== 'kernel-checked') P.push(`${where}: ${n} is ${d.trust}, not kernel-checked`);
  };
  const reported = (where, it) => {
    for (const h of it.commits || []) if (!commits.has(h)) P.push(`${where}: commit ${h} is not in this window`);
    for (const n of it.cites || []) cite(where, n);
  };
  const fresh = (where, title) => {
    for (const { t, date } of memory.recentTitles) {
      if (titleSimilarity(title, t) > 0.6) P.push(`${where}: "${title}" repeats "${t}" (issue of ${date}); find a new angle or a new subject`);
    }
  };

  // The lead and stories: today's news, from the commits.
  if (ed.headline) {
    reported('headline', ed.headline);
    if (!ed.headline.commits?.length) P.push('headline: cite the commits it reports');
    P.push(...plainProblems(ed.headline.dek, 'headline.dek'));
    P.push(...checkComputations(ed.headline.checks, 'headline'));
    fresh('headline', ed.headline.title);
  }
  (ed.stories || []).forEach((s, i) => {
    reported(`stories[${i}]`, s);
    if (!s.commits?.length) P.push(`stories[${i}]: cite the commits it reports`);
    P.push(...plainProblems(s.plain, `stories[${i}].plain`));
    P.push(...checkComputations(s.checks, `stories[${i}]`));
    fresh(`stories[${i}]`, s.title);
  });
  (ed.corrections || []).forEach((c, i) => {
    reported(`corrections[${i}]`, c);
    P.push(...plainProblems(c.plain, `corrections[${i}].plain`));
    P.push(...checkComputations(c.checks, `corrections[${i}]`));
    P.push(...unbackedNumbers([c.plain], c.checks, `corrections[${i}]`));
  });

  // Theorem of the day: never featured before, explained with checked arithmetic.
  const t = ed.theorem_of_the_day;
  if (t) {
    cite('theorem_of_the_day', t.decl);
    if (memory.featuredDecls.has(t.decl)) P.push(`theorem_of_the_day: ${t.decl} was featured on ${memory.featuredDecls.get(t.decl)}; pick another from the candidates`);
    P.push(...plainProblems(t.plain, 'theorem_of_the_day.plain'));
    P.push(...plainProblems(t.example?.setup, 'theorem_of_the_day.example.setup'));
    (t.example?.steps || []).forEach((s, i) => P.push(...plainProblems(s, `theorem_of_the_day.example.steps[${i}]`)));
    if (!t.example?.checks?.length) P.push('theorem_of_the_day.example: give at least one {expression, expected} check for the numbers it uses');
    P.push(...checkComputations(t.example?.checks, 'theorem_of_the_day.example'));
    P.push(...unbackedNumbers([t.plain, t.example?.setup, ...(t.example?.steps || [])], t.example?.checks, 'theorem_of_the_day'));
    fresh('theorem_of_the_day', t.title);
  }

  // Word of the day: the next term on the beginner path, defined once.
  const w = ed.word_of_the_day;
  if (w) {
    const avail = availableTerms(curriculum, new Set(memory.definedTerms.keys())).slice(0, 3).map((x) => x.key);
    if (memory.definedTerms.has(w.key)) P.push(`word_of_the_day: "${w.key}" was defined on ${memory.definedTerms.get(w.key).date}; link to it instead`);
    else if (!avail.includes(w.key)) P.push(`word_of_the_day: "${w.key}" is not next on the path; choose one of ${avail.join(', ')}`);
    P.push(...plainProblems(w.definition, 'word_of_the_day.definition'));
    P.push(...plainProblems(w.example, 'word_of_the_day.example'));
    P.push(...checkComputations(w.checks, 'word_of_the_day'));
    P.push(...unbackedNumbers([w.definition, w.example], w.checks, 'word_of_the_day'));
  }

  // Try it: a small question with a checked answer, not repeated.
  const q = ed.try_it;
  if (q) {
    for (const f of ['question', 'hint', 'answer']) P.push(...plainProblems(q[f], `try_it.${f}`));
    if (!q.checks?.length) P.push('try_it: give at least one {expression, expected} check for the answer');
    P.push(...checkComputations(q.checks, 'try_it'));
    P.push(...unbackedNumbers([q.question, q.hint, q.answer], q.checks, 'try_it'));
    for (const old of memory.recentPuzzles) if (titleSimilarity(q.question, old) > 0.6) P.push(`try_it: too close to a recent puzzle ("${old.slice(0, 60)}…")`);
  }
  return P;
}
