// Compile an issue's Lean tutorial snippets against the library, so every example a reader copies works.
//   checkLean(root, { imports, blocks: [{ label, code, expect? }] }) → { ok, problems, outputs }
// Each block is compiled in one file after the given imports; Lean's JSON messages are mapped back to
// blocks by line. A block fails on any error or `sorry`; if it has `expect`, what Lean printed for it
// (#check, #reduce, #print) must match. Only commands that cannot run programs are allowed: no #eval,
// no IO, no new axioms, no native_decide. Results are cached by content, so re-checks are instant.
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import crypto from 'node:crypto';
import { spawnSync } from 'node:child_process';

const FORBIDDEN = /#eval|#exit|\bIO\b|\bunsafe\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\bSystem\b|implemented_by|@\[extern|\baxiom\b|\bopaque\b|native_decide|\bsorry\b|\badmit\b|^\s*import\b|^\s*set_option\b|#print\s+(?!axioms\b)/m;
const norm = (s) => String(s).replace(/TDLean\./g, '').replace(/\s+/g, ' ').trim();

export function checkLean(root, { imports, blocks }, { cacheFile } = {}) {
  const problems = [];
  for (const b of blocks) {
    const m = String(b.code).match(FORBIDDEN);
    if (m) problems.push(`${b.label}: "${m[0].trim()}" is not allowed in tutorial code (only #check, #reduce, #print axioms, example, theorem, def)`);
    if (!String(b.code).trim()) problems.push(`${b.label}: empty code`);
  }
  if (problems.length) return { ok: false, problems, outputs: {} };

  const key = crypto.createHash('sha256').update(JSON.stringify({ imports, blocks })).digest('hex');
  let cache = {};
  if (cacheFile && fs.existsSync(cacheFile)) { try { cache = JSON.parse(fs.readFileSync(cacheFile, 'utf8')); } catch { cache = {}; } }
  if (cache[key]) return cache[key];

  // One file: imports, then each block on its own lines, remembering which lines belong to which block.
  const lines = [...imports.map((i) => `import ${i}`), ''];
  const ranges = [];
  for (const b of blocks) {
    const start = lines.length + 1;
    lines.push(...String(b.code).split('\n'));
    ranges.push({ b, start, end: lines.length });
    lines.push('');
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'tenmin-lean-'));
  const file = path.join(dir, 'Snippets.lean');
  fs.writeFileSync(file, lines.join('\n') + '\n');
  const r = spawnSync('lake', ['env', 'lean', '--json', file], { cwd: path.join(root, 'lean'), encoding: 'utf8', timeout: 900000, maxBuffer: 64 << 20 });
  fs.rmSync(dir, { recursive: true, force: true });
  if (r.error) return { ok: false, problems: [`Lean could not run: ${r.error.message}`], outputs: {} };

  const outputs = {};
  const owner = (line) => ranges.find((x) => line >= x.start && line <= x.end);
  for (const l of (r.stdout || '').split('\n')) {
    if (!l.trim().startsWith('{')) continue;
    let msg; try { msg = JSON.parse(l); } catch { continue; }
    const o = owner(msg.pos?.line || 0);
    const label = o ? o.b.label : 'imports';
    if (msg.severity === 'error') problems.push(`${label}: Lean error: ${msg.data.split('\n').slice(0, 4).join(' ')}`);
    else if (msg.severity === 'warning' && /sorry/.test(msg.data)) problems.push(`${label}: uses sorry`);
    else if (msg.severity === 'information' && o) (outputs[label] ||= []).push(msg.data);
  }
  if (r.status !== 0 && !problems.length) problems.push(`Lean exited with status ${r.status}: ${(r.stderr || '').slice(0, 300)}`);
  for (const { b } of ranges) {
    if (b.expect == null || b.expect === '') continue;
    const got = norm((outputs[b.label] || []).join('\n'));
    if (got !== norm(b.expect)) problems.push(`${b.label}: the issue says Lean replies "${b.expect}", but Lean replies "${(outputs[b.label] || []).join(' | ') || '(nothing)'}"`);
  }
  const result = { ok: problems.length === 0, problems, outputs };
  if (cacheFile) { cache[key] = result; fs.writeFileSync(cacheFile, JSON.stringify(cache, null, 1)); }
  return result;
}
