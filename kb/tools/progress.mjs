#!/usr/bin/env node
// Yesterday's progress, as facts only, for the newsletter editor agent.
//   node kb/tools/progress.mjs [--date=YYYY-MM-DD] [--since=<rev>] [--until=<rev>]
// Window: the commits after the previous issue's head (recorded in kb/progress/<prev>.json), or,
// for a first issue, the UTC calendar day before --date. Writes kb/progress/<date>.json.
// Everything here is read from git and from mcp/index.json; nothing is summarised or judged.
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { loadIndex } from './lib/web.mjs';

const TOOLS = path.dirname(fileURLToPath(import.meta.url));
const KB = path.resolve(TOOLS, '..');
const ROOT = path.resolve(KB, '..');
const arg = (k) => process.argv.find((a) => a.startsWith(`--${k}=`))?.split('=').slice(1).join('=');
const DATE = arg('date') || new Date().toISOString().slice(0, 10);
const git = (...a) => execFileSync('git', a, { cwd: ROOT, encoding: 'utf8', maxBuffer: 256 << 20 });
const gitq = (...a) => { try { return execFileSync('git', a, { cwd: ROOT, encoding: 'utf8', maxBuffer: 256 << 20, stdio: ['ignore', 'pipe', 'ignore'] }); } catch { return ''; } };

// ── Window ──
const dir = path.join(KB, 'progress');
fs.mkdirSync(dir, { recursive: true });
const prevFile = fs.readdirSync(dir).filter((f) => /^\d{4}-\d\d-\d\d\.json$/.test(f) && f < `${DATE}.json`).sort().pop();
const prev = prevFile ? JSON.parse(fs.readFileSync(path.join(dir, prevFile), 'utf8')) : null;
const until = arg('until') || 'HEAD';
let range, windowNote;
if (arg('since')) { range = [`${arg('since')}..${until}`]; windowNote = `commits after ${arg('since')}`; }
else if (prev?.head) { range = [`${prev.head}..${until}`]; windowNote = `since issue of ${prev.date} (${prev.head.slice(0, 7)})`; }
else {
  const d = new Date(DATE + 'T00:00:00Z');
  const from = new Date(d - 864e5).toISOString().slice(0, 10);
  // First issue: everything from the start of the previous UTC day up to now.
  range = [`--since=${from}T00:00:00Z`, until];
  windowNote = `since ${from} 00:00 UTC (first issue)`;
}
const head = git('rev-parse', until).trim();

// ── Guards: '#print axioms' expectations in the Audit files ──
function guards(rev, file) {
  const src = gitq('show', `${rev}:${file}`);
  const out = new Map();
  for (const m of src.replace(/\n(?!\/-- info:|#|\s*$)/g, ' ').matchAll(/info: '([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])/g)) {
    out.set(m[1], m[3] ? m[3].split(',').map((s) => s.trim()).filter(Boolean).sort() : []);
  }
  return out;
}

const ix = fs.existsSync(path.join(ROOT, 'mcp/index.json')) ? loadIndex(ROOT) : null;
const declsByFile = new Map();
if (ix) for (const d of ix.decls) { if (!declsByFile.has(d.file)) declsByFile.set(d.file, []); declsByFile.get(d.file).push(d); }
// Added lines that look like declarations but have no index entry: private helpers (the exporter
// skips them), or prose that happens to start with a keyword.
const unresolved = new Set();

const log = git('log', '--reverse', '--format=%H%x1f%aI%x1f%s%x1f%b%x1e', ...range).split('\x1e').map((s) => s.trim()).filter(Boolean);
const commits = log.map((rec) => {
  const [hash, date, subject, body] = rec.split('\x1f');
  const numstat = git('show', '--numstat', '--format=', hash).trim().split('\n').filter(Boolean).map((l) => {
    const [a, d, f] = l.split('\t');
    return { file: f, added: +a || 0, deleted: +d || 0 };
  });
  const area = (f) => {
    let m;
    if ((m = f.match(/^lean\/TDLean\/Audit\//))) return 'Audit';
    if ((m = f.match(/^lean\/TDLean\/([^/.]+)/))) return m[1];
    if (f.startsWith('lean/')) return 'lean (other)';
    if (f.startsWith('mcp/')) return 'mcp';
    if (f.startsWith('kb/')) return 'kb';
    if (f.startsWith('docs/')) return 'docs';
    return 'Rocq / other';
  };
  const areas = {};
  for (const n of numstat) { const a = area(n.file); areas[a] = areas[a] || { files: 0, added: 0, deleted: 0 }; areas[a].files++; areas[a].added += n.added; areas[a].deleted += n.deleted; }

  // New declarations: added `theorem/lemma/def/...` lines, resolved against the index by file.
  const diff = gitq('show', '--unified=0', '--format=', hash, '--', 'lean/TDLean/*.lean', 'lean/TDLean/**/*.lean');
  const newDecls = [];
  let file = null;
  for (const line of diff.split('\n')) {
    const f = line.match(/^\+\+\+ b\/(.*)$/);
    if (f) { file = f[1]; continue; }
    const m = line.match(/^\+\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|structure|class|instance|abbrev)\s+([^\s:({[]+)/);
    if (!m || !file || file.includes('/Audit/')) continue;
    const cand = (declsByFile.get(file) || []).find((d) => d.name === m[2] || d.name.endsWith('.' + m[2]));
    if (cand) newDecls.push({ name: cand.name, kind: cand.kind, trust: cand.trust, file, line: cand.line, doc: (cand.doc || '').slice(0, 200) });
    else { newDecls.push({ name: m[2], kind: m[1], trust: null, file, unresolved: true }); unresolved.add(file); }
  }

  // Guard changes: which headlines gained a guard, lost an axiom, or gained one.
  const audit = numstat.filter((n) => n.file.startsWith('lean/TDLean/Audit/') || n.file === 'lean/TDLean/Audit.lean');
  const guardsAdded = [], axiomsDropped = [], axiomsGained = [];
  for (const { file: af } of audit) {
    const before = guards(`${hash}^`, af), after = guards(hash, af);
    for (const [n, ax] of after) {
      if (!before.has(n)) { guardsAdded.push({ name: n, axioms: ax }); continue; }
      const b = before.get(n);
      const lost = b.filter((x) => !ax.includes(x)), gained = ax.filter((x) => !b.includes(x));
      if (lost.length) axiomsDropped.push({ name: n, lost, now: ax });
      if (gained.length) axiomsGained.push({ name: n, gained, now: ax });
    }
  }

  // ORACLE links (Rocq ↔ Lean correspondences) added, and ledger lines added.
  const leanAdded = diff.split('\n').filter((l) => l.startsWith('+'));
  const oracle = leanAdded.filter((l) => /ORACLE:/.test(l)).length;
  const oraclePending = leanAdded.filter((l) => /ORACLE \(pending\)/.test(l)).length;
  const ledger = gitq('show', '--unified=0', '--format=', hash, '--', 'lean/LEDGER.md', 'lean/TDLean/*/README.md')
    .split('\n').filter((l) => l.startsWith('+') && !l.startsWith('+++')).map((l) => l.slice(1)).join('\n').slice(0, 2500);

  return {
    hash: hash.slice(0, 7), date, subject, body: body.trim().slice(0, 1500),
    areas, newDecls: newDecls.slice(0, 40), newDeclCount: newDecls.length,
    guardsAdded: guardsAdded.length, guardsAddedSample: guardsAdded.slice(0, 10),
    axiomsDropped, axiomsGained,
    oracleLinksAdded: oracle, oraclePendingAdded: oraclePending,
    ledgerAdded: ledger,
  };
});

// ── Totals ──
const sum = (f) => commits.reduce((s, c) => s + f(c), 0);
const areaTotals = {};
for (const c of commits) for (const [a, v] of Object.entries(c.areas)) { areaTotals[a] = areaTotals[a] || { commits: 0, added: 0 }; areaTotals[a].commits++; areaTotals[a].added += v.added; }
const choiceLost = commits.flatMap((c) => c.axiomsDropped.filter((x) => x.lost.includes('Classical.choice')).map((x) => x.name));
const out = {
  date: DATE, window: windowNote, head, previous: prev?.date || null,
  index: ix ? { built: ix.mtime.toISOString(), files_with_unresolved_names: [...unresolved] } : null,
  totals: {
    commits: commits.length, new_declarations: sum((c) => c.newDeclCount), guards_added: sum((c) => c.guardsAdded),
    headlines_lost_choice: choiceLost.length, headlines_gained_axioms: sum((c) => c.axiomsGained.length),
    oracle_links_added: sum((c) => c.oracleLinksAdded), areas: areaTotals,
  },
  commits,
};
fs.writeFileSync(path.join(dir, `${DATE}.json`), JSON.stringify(out, null, 2) + '\n');
console.log(`progress ${DATE}: ${commits.length} commits (${windowNote}), ${out.totals.new_declarations} new declarations, ${out.totals.guards_added} guards added, ${choiceLost.length} headlines lost Classical.choice${unresolved.size ? `; unresolved names in ${unresolved.size} files (private or prose)` : ''}`);
