#!/usr/bin/env node
// The writer: drafts one lesson of the season from its entry in the list.
//
//   node kb/tools/writer.ts <lesson-id> [--model=claude-opus-5-5]
//
// Reads the brief (kb/issues/season-1.json), the lessons already published (for the recap, the words
// the reader knows, and to avoid repeats) and the Lean index. Read-only tools, no filesystem or shell.
// Finishes with `submit_lesson`, which runs the same checks as `press check` (lib/press.mjs); only an
// accepted lesson is written, to kb/issues/drafts/<id>.json. Publishing is the press's job, not the writer's.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import Anthropic from '@anthropic-ai/sdk';
import { betaZodTool } from '@anthropic-ai/sdk/helpers/beta/zod';
import { z } from 'zod';
import { loadIndex } from './lib/web.mjs';
import { evaluate } from './lib/evaluate.mjs';
import { checkLean } from './lib/leancheck.mjs';
import { paths, loadSeason, loadSchedule, publishedUpTo, checkLesson, editorNotes, draftOf, MIN_WORDS, MAX_WORDS } from './lib/press.mjs';

const TOOLS = path.dirname(fileURLToPath(import.meta.url));
const KB = path.resolve(TOOLS, '..');
const ROOT = path.resolve(KB, '..');
const ID = process.argv.slice(2).find((a) => !a.startsWith('--'));
const MODEL = process.argv.find((a) => a.startsWith('--model='))?.split('=')[1] ?? 'claude-opus-5-5';

const season = loadSeason(KB);
const sch = loadSchedule(KB);
const entry = ID ? season.byId.get(ID) : undefined;
if (!entry || !sch.lessons[ID!]) { console.error(`Unknown or unscheduled lesson: ${ID}`); process.exit(1); }
const date: string = sch.lessons[ID!].date;
const ix = loadIndex(ROOT);
const prevDate = new Date(Date.parse(date + 'T12:00:00Z') - 864e5).toISOString().slice(0, 10);
const published = publishedUpTo(KB, season, sch, prevDate);
const glossary = new Map<string, any>(published.flatMap((p: any) => (p.terms ?? []).map((t: any) => [t.key, { ...t, lesson: p.id }])));
const curriculum = JSON.parse(fs.readFileSync(path.join(KB, 'curriculum.json'), 'utf8'));
const json = (x: unknown) => JSON.stringify(x, null, 1);

// ── Tools ──
const brief = betaZodTool({
  name: 'lesson_brief',
  description: "Today's commission: the issue's question, objectives, the words it must define (with hints), its anchor theorems and seeds, where it sits in the season, and the lessons it builds on. Start here.",
  inputSchema: z.object({}),
  run: async () => {
    const i = season.order.findIndex((l: any) => l.id === ID);
    const next = season.order[i + 1];
    return json({
      season: { title: season.title, audience: season.audience, minutes: season.minutes, lesson_number: i + 1, of: season.order.length },
      lesson: { ...entry, date },
      words_to_define: entry.terms.map((k: string) => curriculum.terms.find((t: any) => t.key === k)),
      builds_on: entry.builds_on.map((b: string) => { const p = published.find((x: any) => x.id === b); return p ? { id: b, title: p.title, question: p.question, terms: (p.terms ?? []).map((t: any) => t.term) } : { id: b, note: 'not yet published' }; }),
      next_lesson: next ? { id: next.id, title: next.title, question: next.question } : null,
      length: { min_words: MIN_WORDS, max_words: MAX_WORDS },
      editor_notes: editorNotes(sch, ID!),
      previous_draft: editorNotes(sch, ID!).length ? draftOf(KB, ID!) : null,
    });
  },
});

const seasonSoFar = betaZodTool({
  name: 'season_so_far',
  description: 'Every issue already published: title, question, worked example and exercise (so you do not repeat them), and the glossary of words the reader knows, with definitions. Use known words freely; they are linked automatically.',
  inputSchema: z.object({}),
  run: async () => json({
    lessons: published.map((p: any) => ({ id: p.id, date: p.date, title: p.title, question: p.question, example: p.worked_example?.setup, exercise: p.exercise?.question, lean_idea: p.lean?.idea })),
    lean_words_taught: published.flatMap((p: any) => (p.lean?.new ?? []).map((w: any) => w.token)),
    glossary: [...glossary.values()].map((t: any) => ({ key: t.key, term: t.term, definition: t.definition, lesson: t.lesson })),
  }),
});

const statement = betaZodTool({
  name: 'statement',
  description: 'The exact Lean statement of a declaration (type, docstring, trust, axioms). Your decoding must reproduce the type exactly, split into lines.',
  inputSchema: z.object({ name: z.string() }),
  run: async ({ name }) => {
    const d = ix.byName.get(name) ?? ix.byName.get('TDLean.' + name);
    return d ? json({ name: d.name, kind: d.kind, trust: d.trust, axioms: d.axioms, doc: d.doc, type: d.type, uses: (d.uses ?? []).slice(0, 12) }) : `Not in the index: ${name}`;
  },
});

const searchDecls = betaZodTool({
  name: 'search_declarations',
  description: 'Search declaration names and docstrings, e.g. to find a definition used in an anchor statement.',
  inputSchema: z.object({ query: z.string() }),
  run: async ({ query }) => {
    const ws = query.toLowerCase().split(/\s+/).filter(Boolean);
    return json(ix.decls.filter((d: any) => ws.every((w) => `${d.name} ${d.doc ?? ''}`.toLowerCase().includes(w))).slice(0, 12).map((d: any) => ({ name: d.name, kind: d.kind, doc: (d.doc ?? '').slice(0, 160) })));
  },
});

const calculate = betaZodTool({
  name: 'calculate',
  description: 'Exact integer arithmetic (the checker\'s evaluator): + - * / % ^ mod; gcd lcm min max abs fact binom phi isPrime divides eq lt; sum(k, a, b, expr), prod(k, a, b, expr). Every number of 10 or more in the lesson must appear in some check.',
  inputSchema: z.object({ expression: z.string() }),
  run: async ({ expression }) => { try { return String(evaluate(expression)); } catch (e: any) { return `error: ${e.message}`; } },
});

// ── The lesson ──
const Check = z.object({ expression: z.string(), expected: z.string() });
const Lesson = z.object({
  title: z.string().max(80),
  recap: z.string().max(400).describe('An opening of two or three sentences that sets the scene for a reader who has not read other issues (for the first issue, a welcome that says what 10 min math is: a small piece of mathematics a day, built on a library checked by computer).'),
  question: z.string().max(200).describe("Today's question, as in the brief or sharper."),
  sections: z.array(z.object({ heading: z.string().max(60), body: z.string().max(900) })).min(2).max(4).describe('The idea, step by step. Small numbers before general statements.'),
  worked_example: z.object({ setup: z.string().max(300), steps: z.array(z.string().max(220)).min(2).max(6), checks: z.array(Check).min(1) }),
  lean: z.object({
    idea: z.string().max(90).describe("The Lean idea from the brief (entry.lean), in plain words."),
    intro: z.string().max(400).describe('One or two sentences: what the reader will be able to do in Lean after this.'),
    steps: z.array(z.object({
      explain: z.string().max(500).describe('What this step shows, in plain words; read every new symbol aloud.'),
      code: z.string().max(400).describe('A short Lean snippet that compiles. Only #check, #reduce, #print axioms, example, theorem, def.'),
      lean_says: z.string().max(200).optional().describe("For #check / #reduce / #print: exactly what Lean prints (use try_lean to see it)."),
    })).min(2).max(5),
    new: z.array(z.object({ token: z.string(), meaning: z.string().max(200) })).min(1).max(5).describe('Lean words or symbols introduced today; never ones taught in earlier issues.'),
    real_thing: z.object({
      decl: z.string().describe("One of the issue's anchors."),
      intro: z.string().max(300),
      decode: z.array(z.object({ code: z.string(), reading: z.string().max(240) })).min(2).max(10).describe('The anchor statement split into consecutive pieces; joined, exactly the statement.'),
      why_trust: z.string().max(400),
    }),
    your_turn: z.object({ task: z.string().max(300), hint: z.string().max(200), solution: z.string().max(400).describe('Lean that compiles.') }),
  }),
  exercise: z.object({ question: z.string().max(300), hint: z.string().max(200), answer: z.string().max(500), checks: z.array(Check).min(1) }),
  terms: z.array(z.object({ key: z.string(), term: z.string(), definition: z.string().max(400), example: z.string().max(300), checks: z.array(Check).optional() })).describe('Exactly the words the brief commissions.'),
  next: z.string().max(240).describe('One or two sentences about tomorrow\'s issue.'),
  cites: z.array(z.string()).optional().describe('Other library theorems mentioned.'),
  checks: z.array(Check).optional().describe('Numbers used in recap and sections.'),
});
type Lesson = z.infer<typeof Lesson>;

let accepted: (Lesson & { id: string }) | null = null;
const tryLean = betaZodTool({
  name: 'try_lean',
  description: "Compile Lean snippets against the library (imports the issue's anchor modules) and see exactly what Lean replies. Use it for every tutorial step and the solution before submitting. Only #check, #reduce, #print axioms, example, theorem, def are allowed.",
  inputSchema: z.object({ snippets: z.array(z.string()).min(1).max(8) }),
  run: async ({ snippets }) => {
    const imports = [...new Set(entry.anchors.map((n: string) => ix.byName.get(n)?.module).filter(Boolean))];
    const r = checkLean(ROOT, { imports, blocks: snippets.map((code, i) => ({ label: `snippet ${i + 1}`, code })) });
    return json({ ok: r.ok, problems: r.problems, lean_replies: r.outputs });
  },
});

const submit = betaZodTool({
  name: 'submit_lesson',
  description: 'Submit the lesson to the fact-checker and copy desk. Problems come back as a list; fix them all and submit again. Stop when it returns ACCEPTED.',
  inputSchema: Lesson,
  run: async (lesson) => {
    const L = { id: ID!, ...lesson };
    const problems = checkLesson(L, { ix, season, published, glossaryKeys: new Set(glossary.keys()), root: ROOT });
    if (problems.length) return `REJECTED (${problems.length}):\n- ${problems.join('\n- ')}`;
    accepted = L;
    return 'ACCEPTED. Stop now.';
  },
});

const SYSTEM = `You write one issue of 10 min math: a small piece of mathematics for beginners, read in about ${season.minutes} minutes, one a day. ${season.audience} It is not a course. Each issue must stand on its own for a reader who missed every other one, and reward the reader who did not. Every issue is built on a real library of mathematics that a computer has checked (TDLean, written in the Lean proof assistant, connected to mathlib): everything the issue says is proved, it can show.

An issue has, in order: a short opening that sets the scene (it may nod to an earlier issue, but must not depend on it), today's question, 2–4 short sections with the idea, a worked example, "Learn Lean" (a short tutorial on the brief's Lean idea: 2–5 steps of explanation and code the reader can type, the new Lean words, the anchor theorem decoded piece by piece as "the real thing", and a "your turn" exercise in Lean), an exercise with hint and answer, the new words, and a line about tomorrow.

Teach well:
- The issue is laid out as I. The idea (opening, sections, worked example), II. In Lean (tutorial, the real thing), III. Your turn (pencil and Lean exercises side by side), then a Remember box. Each new word's definition is shown as a note beside the first section that uses it, so introduce each word in the section that needs it. The brief's objectives are printed at the top as the promise of the issue: make sure the issue delivers each one.
- Start with something the reader can picture or count. Small numbers first, the general rule after.
- One idea per paragraph, short sentences. Explain every new word the first time, in the same sentence.
- Words from earlier issues (season_so_far) are linked automatically; use them, but give a few words of reminder the first time, since today's reader may not have seen them.
- Learn Lean is the series' signature: each issue teaches one Lean idea (the brief's lean field), building on the Lean words earlier issues taught (season_so_far lists them). Every snippet must compile: run it with try_lean first, and copy Lean's reply exactly into lean_says. Read Lean symbols aloud (∀ "for every", → "then", ∣ "divides", % "the remainder after dividing by", ∧ "and", ∨ "or", ¬ "it is not the case that", ∃ "there is"). Explain names like Nat.Prime the first time they appear.
- Make the exercise doable with pencil and paper in a few minutes. Never repeat an earlier example or exercise.

Be exact:
- Read every theorem you mention with statement, and never claim more than it says. Name its hypotheses in plain words.
- Background that is standard school mathematics needs no citation; claims about what the library proves do.
- Every number goes through calculate and into a check. No Lean names, code or TeX in reader text (only in the decode code pieces). No hype.

If the brief has editor_notes, this is a revision: address every note, keep what the editor did not question, and do not argue with the notes in the lesson text.

Order: lesson_brief → season_so_far → statement on the anchors (and on definitions they use) → try_lean for every snippet → calculate → submit_lesson.`;

const client = new Anthropic();
const runner = client.beta.messages.toolRunner({
  model: MODEL,
  max_tokens: 64000,
  max_iterations: 60,
  output_config: { effort: 'high' },
  betas: ['server-side-fallback-2026-07-01'],
  fallbacks: 'default',
  cache_control: { type: 'ephemeral' },
  system: SYSTEM,
  tools: [brief, seasonSoFar, statement, searchDecls, calculate, tryLean, submit],
  messages: [{ role: 'user', content: `Write lesson ${ID}, "${entry.title}", scheduled for ${date}.` }],
});

let turns = 0;
for await (const message of runner) {
  turns++;
  const calls = message.content.filter((b) => b.type === 'tool_use').map((b: any) => b.name);
  console.error(`turn ${turns}: ${message.stop_reason}${calls.length ? ' → ' + calls.join(', ') : ''}`);
  if (message.stop_reason === 'refusal') { console.error('The model declined:', message.stop_details); process.exit(2); }
  if (accepted) break;
}
if (!accepted) { console.error(`No accepted draft after ${turns} turns.`); process.exit(3); }
const out = path.join(paths(KB).drafts, `${ID}.json`);
fs.writeFileSync(out, JSON.stringify({ ...(accepted as object), drafted: new Date().toISOString(), writer: MODEL }, null, 2) + '\n');
console.log(`draft → ${path.relative(ROOT, out)} (${turns} turns)`);
