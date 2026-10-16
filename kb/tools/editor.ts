#!/usr/bin/env node
// The newsletter editor: an agent that writes each day's issue for readers who are new to maths.
//
//   node kb/tools/editor.ts [--date=YYYY-MM-DD] [--model=claude-opus-5-5]
//
// Inputs: yesterday's commits (kb/progress/<date>.json), the Lean index, the beginner curriculum
// (kb/curriculum.json) and every past issue (kb/newsletter/*.editorial.json) as memory.
// The agent has read-only tools and no filesystem or shell. It finishes with `submit_issue`, whose
// checks (lib/editorial.mjs, the same ones the build re-runs) reject: uncited or unchecked claims,
// anything already used in a past issue, Lean names or long sentences in beginner text, and any
// number in an example that the evaluator does not confirm. The agent revises until accepted.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import Anthropic from '@anthropic-ai/sdk';
import { betaZodTool } from '@anthropic-ai/sdk/helpers/beta/zod';
import { z } from 'zod';
import { computeWeb, snapshot } from './lib/web.mjs';
import { computeGaps } from './lib/gaps.mjs';
import { evaluate } from './lib/evaluate.mjs';
import { loadMemory, loadCurriculum, availableTerms, theoremCandidates, checkEditorial } from './lib/editorial.mjs';

const TOOLS = path.dirname(fileURLToPath(import.meta.url));
const KB = path.resolve(TOOLS, '..');
const ROOT = path.resolve(KB, '..');
const arg = (k: string) => process.argv.find((a) => a.startsWith(`--${k}=`))?.split('=')[1];
const DATE = arg('date') ?? new Date().toISOString().slice(0, 10);
const MODEL = arg('model') ?? 'claude-opus-5-5';

const progressPath = path.join(KB, 'progress', `${DATE}.json`);
if (!fs.existsSync(progressPath)) {
  console.error(`No ${path.relative(ROOT, progressPath)}; run kb/tools/progress.mjs --date=${DATE} first.`);
  process.exit(1);
}
const progress = JSON.parse(fs.readFileSync(progressPath, 'utf8'));
const web = computeWeb(ROOT);
const ix = web.ix;
const snap = snapshot(web, DATE);
const gaps = computeGaps(web);
const memory = loadMemory(KB, DATE);
const curriculum = loadCurriculum(KB);
const commitByHash = new Map<string, any>(progress.commits.map((c: any) => [c.hash, c]));
const short = (n: string) => n.replace(/^TDLean\./, '');
const json = (x: unknown) => JSON.stringify(x, null, 1);
const resolve = (name: string): any => {
  const n = name.replace(/^`|`$/g, '');
  return ix.byName.get(n) ?? ix.byName.get('TDLean.' + n) ?? (ix.bySuffix.get(n)?.length === 1 ? ix.bySuffix.get(n)[0] : undefined);
};

// ── Tools (read-only) ──
const listCommits = betaZodTool({
  name: 'list_commits',
  description: "Yesterday's commits, one line each: hash, subject, areas, new declarations, new axiom guards, headlines that lost axioms. The news comes from here.",
  inputSchema: z.object({}),
  run: async () => json({
    window: progress.window, totals: progress.totals,
    commits: progress.commits.map((c: any) => ({ hash: c.hash, subject: c.subject, new_declarations: c.newDeclCount, guards_added: c.guardsAdded, lost_axioms: c.axiomsDropped.length, areas: Object.keys(c.areas) })),
  }),
});

const commitDetail = betaZodTool({
  name: 'commit_detail',
  description: 'One commit in full: message, declarations added, headlines that lost or gained axioms, and the lines it added to the ledger and READMEs (where findings such as false Rocq claims are written up).',
  inputSchema: z.object({ hash: z.string() }),
  run: async ({ hash }) => {
    const c = commitByHash.get(hash.slice(0, 7));
    if (!c) return `No commit ${hash} in this window.`;
    return json({ ...c, newDecls: c.newDecls.map((d: any) => ({ ...d, name: short(d.name) })), axiomsDropped: c.axiomsDropped.slice(0, 40).map((x: any) => ({ ...x, name: short(x.name) })) });
  },
});

const statement = betaZodTool({
  name: 'statement',
  description: 'The exact Lean statement of a declaration: type, docstring, trust label, axioms, how many declarations use it. Read it before you explain or cite it.',
  inputSchema: z.object({ name: z.string() }),
  run: async ({ name }) => {
    const d = resolve(name);
    return d ? json({ name: d.name, kind: d.kind, trust: d.trust, axioms: d.axioms, used_by: ix.usedByCount.get(d.name) ?? 0, doc: d.doc, type: d.type }) : `Not in the index: ${name}`;
  },
});

const searchDecls = betaZodTool({
  name: 'search_declarations',
  description: 'Search declaration names and docstrings by words. Up to 12 matches.',
  inputSchema: z.object({ query: z.string() }),
  run: async ({ query }) => {
    const ws = query.toLowerCase().split(/\s+/).filter(Boolean);
    const hits = ix.decls.filter((d: any) => ws.every((w) => `${d.name} ${d.doc ?? ''}`.toLowerCase().includes(w)))
      .sort((a: any, b: any) => (ix.usedByCount.get(b.name) ?? 0) - (ix.usedByCount.get(a.name) ?? 0)).slice(0, 12);
    return json(hits.map((d: any) => ({ name: d.name, kind: d.kind, trust: d.trust, doc: (d.doc ?? '').slice(0, 160) })));
  },
});

const pastIssues = betaZodTool({
  name: 'past_issues',
  description: 'What earlier issues already covered: headlines, story titles, Theorems of the day, words defined (with their definitions), and puzzles. Do not repeat any of it. Link back to a defined word instead of explaining it again.',
  inputSchema: z.object({}),
  run: async () => json({
    issues: memory.issues.slice(-30).map((e: any) => ({ date: e.date, headline: e.headline?.title, stories: (e.stories ?? []).map((s: any) => s.title), theorem_of_the_day: e.theorem_of_the_day?.decl, word: e.word_of_the_day?.term, puzzle: e.try_it?.question })),
    glossary: [...memory.definedTerms.values()].map((t: any) => ({ key: t.key, term: t.term, definition: t.definition, date: t.date })),
  }),
});

const beginnerPath = betaZodTool({
  name: 'beginner_path',
  description: "The curriculum: who the reader is, which words they already know, and the next words they are ready for (all prerequisites known). Today's Word of the day must be one of the first three ready words; choose the one that best helps today's news.",
  inputSchema: z.object({}),
  run: async () => {
    const known = new Set(memory.definedTerms.keys());
    return json({ audience: curriculum.audience, known: [...known], ready: availableTerms(curriculum, known).slice(0, 3), later: availableTerms(curriculum, known).slice(3, 8).map((t: any) => t.term) });
  },
});

const candidates = betaZodTool({
  name: 'theorem_candidates',
  description: 'Theorems from the library that have never been a Theorem of the day, ranked for a beginner (short, documented, elementary first; the ranking changes daily). Pick one you can explain with small numbers, or search for a better one.',
  inputSchema: z.object({}),
  run: async () => json(theoremCandidates(ix, memory, DATE, 12)),
});

const calculate = betaZodTool({
  name: 'calculate',
  description: 'Exact integer arithmetic, the same evaluator the checks use. Operators + - * / % ^ (and "mod"); functions gcd lcm min max abs fact binom phi isPrime divides sum(k, a, b, expr) prod(k, a, b, expr). Use it for every number in an example or puzzle, then put the same expression in that item\'s checks.',
  inputSchema: z.object({ expression: z.string() }),
  run: async ({ expression }) => { try { return String(evaluate(expression)); } catch (e: any) { return `error: ${e.message}`; } },
});

const webState = betaZodTool({
  name: 'web_state',
  description: "The concept web's numbers and the top of the queue, for context.",
  inputSchema: z.object({}),
  run: async () => json({ bridges: snap.bridges, by_status: snap.by_status, concepts: web.concepts.map((c: any) => ({ key: c.key, title: c.title, bridges: c.count })), queue: gaps.slice(0, 5).map((g: any) => g.title) }),
});

// ── The issue ──
const Check = z.object({ expression: z.string(), expected: z.string() });
const Names = z.array(z.string()).describe('Full Lean declaration names (TDLean.…), each kernel-checked.');
const Hashes = z.array(z.string()).describe('7-character commit hashes from list_commits.');
const Issue = z.object({
  headline: z.object({
    title: z.string().max(90).describe('Plain words a newcomer understands. No Lean names.'),
    dek: z.string().max(400).describe('Two or three short sentences: what happened and why anyone should care. Beginner text.'),
    detail: z.string().max(500).optional().describe('For readers who know some maths: the precise statement. Lean names allowed in backticks.'),
    checks: z.array(Check).optional(),
    commits: Hashes, cites: Names,
  }),
  stories: z.array(z.object({
    kicker: z.enum(['core', 'choice', 'port', 'bridge', 'finding', 'ladder']),
    title: z.string().max(90),
    plain: z.string().max(700).describe('Beginner text: start from something familiar, use small numbers, one idea per sentence.'),
    detail: z.string().max(500).optional(),
    checks: z.array(Check).optional().describe('For any arithmetic or counting facts the story states (not for figures quoted from commits).'),
    commits: Hashes, cites: Names,
  })).min(1).max(3).describe('The other news worth a newcomer\'s time. Fewer, better stories.'),
  theorem_of_the_day: z.object({
    decl: z.string().describe('From theorem_candidates or search; never featured before.'),
    title: z.string().max(80).describe('What the theorem says, in plain words.'),
    plain: z.string().max(600).describe('What it says and why it is true or interesting, for a beginner.'),
    example: z.object({
      setup: z.string().max(300).describe('A concrete case with small numbers.'),
      steps: z.array(z.string().max(200)).min(1).max(5).describe('Each step a short sentence a reader can check by hand.'),
      checks: z.array(Check).min(1).describe('Every number in setup and steps, as an expression and its value.'),
    }),
    detail: z.string().max(400).optional(),
  }),
  word_of_the_day: z.object({
    key: z.string().describe('From beginner_path ready list.'),
    term: z.string(),
    definition: z.string().max(400).describe('Two or three sentences, no jargon the reader has not met.'),
    example: z.string().max(300),
    checks: z.array(Check).optional(),
  }),
  try_it: z.object({
    question: z.string().max(300).describe('A small question solvable with pencil and paper in a few minutes, connected to today\'s issue.'),
    hint: z.string().max(200),
    answer: z.string().max(400).describe('The answer with the reasoning, printed at the bottom of the issue.'),
    checks: z.array(Check).min(1),
  }),
  corrections: z.array(z.object({
    claim: z.string().max(240), finding: z.string().max(400),
    plain: z.string().max(400).describe('Why it is false, with the smallest counterexample, for a beginner.'),
    checks: z.array(Check).optional().describe('The counterexample\'s numbers.'),
    commits: Hashes, cites: Names,
  })).describe('Rocq statements the port showed false, if the commits record any. Empty otherwise.'),
  numbers: z.string().max(300).optional(),
});
type Issue = z.infer<typeof Issue>;

let accepted: Issue | null = null;
const submitIssue = betaZodTool({
  name: 'submit_issue',
  description: 'Submit the issue for checking. Problems come back as a list; fix every one and submit again. Stop when it returns ACCEPTED.',
  inputSchema: Issue,
  run: async (issue) => {
    // Normalise names to full index names first, so the checks and the build see the same thing.
    const full = (n: string) => resolve(n)?.name ?? n;
    const norm: Issue = {
      ...issue,
      headline: { ...issue.headline, cites: issue.headline.cites.map(full) },
      stories: issue.stories.map((s) => ({ ...s, cites: s.cites.map(full) })),
      corrections: issue.corrections.map((c) => ({ ...c, cites: c.cites.map(full) })),
      theorem_of_the_day: { ...issue.theorem_of_the_day, decl: full(issue.theorem_of_the_day.decl) },
    };
    const problems = checkEditorial(norm, { ix, commits: new Set(commitByHash.keys()), memory, curriculum });
    if (problems.length) return `REJECTED (${problems.length}):\n- ${problems.join('\n- ')}`;
    accepted = norm;
    return 'ACCEPTED. Stop now.';
  },
});

const SYSTEM = `You write "The td-theory Factory", a daily newsletter that introduces mathematics to people who are new to it, through a real, machine-checked library (TDLean, in the Lean proof assistant). The reader: ${curriculum.audience}

Every issue has five parts:
1. The lead and 1–3 stories: what changed in the library yesterday (from the commits), explained so a newcomer understands why it matters.
2. Theorem of the day: one theorem from the library, new to the newsletter, explained with a worked example in small numbers.
3. Word of the day: the next word on the beginner path, defined once and for good.
4. Try it: a short pencil-and-paper question tied to the issue, with the answer at the bottom.
5. Corrections: Rocq claims the port showed false, if any. Readers love a counterexample.

Make it worth reading every day:
- Call past_issues first. Never repeat a headline, story angle, theorem, word or puzzle. If yesterday covered a topic, today's story about it must say what is new, under a new title.
- Choose by what a newcomer would find surprising or useful, not by commit size. Big porting waves are usually one short story, or none.
- Start from something familiar: a number, a clock, a deck of cards, a grid. Then the idea. Then why the library cares.
- Use words from the glossary freely (they will be linked). Introduce at most one new technical word per section, and explain it in the same sentence.
- Short sentences. Concrete numbers. No Lean names, code or TeX in plain text; put names in cites and precise statements in detail.

Truthfulness:
- News items cite the commits they report and the theorems they rest on. Read each theorem with statement before describing it, and do not claim more than it says.
- Background that is standard mathematics (what a prime is) needs no citation. Claims about what the library proved do.
- Every number in an example, puzzle, definition or correction goes through calculate and into that item's checks; numbers of 10 or more that are not backed by a check are rejected.
- Never call a Rocq claim false unless a cited Lean theorem refutes it. No hype, no exclamation marks, no promises about future results.

Work in this order: past_issues → beginner_path → list_commits and commit_detail → theorem_candidates → statement for everything you cite → calculate for every number → submit_issue.`;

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
  tools: [pastIssues, beginnerPath, listCommits, commitDetail, candidates, statement, searchDecls, calculate, webState, submitIssue],
  messages: [{ role: 'user', content: `Write the issue for ${DATE}. Commits: ${progress.window}. Past issues on record: ${memory.issues.length}.` }],
});

let turns = 0;
const usage = { input: 0, output: 0, cache_read: 0, cache_write: 0 };
for await (const message of runner) {
  turns++;
  usage.input += message.usage.input_tokens;
  usage.output += message.usage.output_tokens;
  usage.cache_read += message.usage.cache_read_input_tokens ?? 0;
  usage.cache_write += message.usage.cache_creation_input_tokens ?? 0;
  const calls = message.content.filter((b) => b.type === 'tool_use').map((b: any) => b.name);
  console.error(`turn ${turns}: ${message.stop_reason}${calls.length ? ' → ' + calls.join(', ') : ''}`);
  if (message.stop_reason === 'refusal') { console.error('The model declined:', message.stop_details); process.exit(2); }
  if (accepted) break;
}
if (!accepted) { console.error(`No accepted issue after ${turns} turns; the build falls back to the computed issue.`); process.exit(3); }

const out = path.join(KB, 'newsletter', `${DATE}.editorial.json`);
fs.writeFileSync(out, JSON.stringify({ date: DATE, model: MODEL, window: progress.window, head: progress.head, written: new Date().toISOString(), usage, ...(accepted as Issue) }, null, 2) + '\n');
console.log(`editorial → ${path.relative(ROOT, out)} (${turns} turns; ${usage.input + usage.cache_read + usage.cache_write} input / ${usage.output} output tokens)`);
