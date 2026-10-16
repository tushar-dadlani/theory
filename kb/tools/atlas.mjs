#!/usr/bin/env node
// The atlas of mathematics (kb/atlas): check it and draw its map.
//   node kb/tools/atlas.mjs check [--area=number] [--no-lean]
//   node kb/tools/atlas.mjs map
// check: schema, unique ids, `needs` resolve and form no cycle, prompt arithmetic is right, td anchors
// are kernel-checked in mcp/index.json, mathlib anchors compile (statements of all anchors go to anchors/<area>.json).
// map: writes kb/atlas/MAP.md.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { checkComputations } from './lib/evaluate.mjs';
import { checkLean } from './lib/leancheck.mjs';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const DIR = path.join(ROOT, 'kb/atlas');
const KINDS = new Set(['definition', 'fact', 'method']);
const args = Object.fromEntries(process.argv.slice(3).map((a) => { const [k, v] = a.replace(/^--/, '').split('='); return [k, v ?? true]; }));
const read = (f) => JSON.parse(fs.readFileSync(f, 'utf8'));

export function loadAtlas() {
  const { areas } = read(path.join(DIR, 'areas.json'));
  const files = {};
  for (const a of areas) {
    const f = path.join(DIR, 'ideas', `${a.key}.json`);
    files[a.key] = fs.existsSync(f) ? read(f) : { area: a.key, imports: [], ideas: [] };
  }
  return { areas, files };
}

/** Ids on a cycle of `edges` (Map id → [ids]), or [] if there is none. */
function findCycle(edges) {
  const state = new Map();
  const stack = [];
  const visit = (v) => {
    state.set(v, 1); stack.push(v);
    for (const w of edges.get(v) || []) {
      if (state.get(w) === 1) return [...stack.slice(stack.indexOf(w)), w];
      if (!state.has(w)) { const c = visit(w); if (c.length) return c; }
    }
    state.set(v, 2); stack.pop();
    return [];
  };
  for (const v of edges.keys()) if (!state.has(v)) { const c = visit(v); if (c.length) return c; }
  return [];
}

function check({ only, lean }) {
  const { areas, files } = loadAtlas();
  const problems = [];
  const warn = [];
  const bigIds = new Set(areas.flatMap((a) => a.big_ideas.map((b) => `${a.key}.${b.key}`)));
  const bigEdges = new Map();
  for (const a of areas) for (const b of a.big_ideas) {
    for (const n of b.needs) if (!bigIds.has(n)) problems.push(`areas.json: ${a.key}.${b.key} needs unknown big idea ${n}`);
    bigEdges.set(`${a.key}.${b.key}`, b.needs);
  }
  const bc = findCycle(bigEdges);
  if (bc.length) problems.push(`areas.json: big ideas form a cycle: ${bc.join(' → ')}`);

  const all = new Map();
  for (const [key, F] of Object.entries(files)) for (const I of F.ideas) {
    if (all.has(I.id)) problems.push(`${key}: duplicate id ${I.id}`);
    all.set(I.id, { ...I, area: key });
  }
  const index = new Map(read(path.join(ROOT, 'mcp/index.json')).decls.map((d) => [d.name, d]));

  for (const a of areas) {
    if (only && a.key !== only) continue;
    const F = files[a.key];
    const bigs = new Set(a.big_ideas.map((b) => b.key));
    const at = (I, m) => problems.push(`${a.key}: ${I.id || '(no id)'}: ${m}`);
    const mathlib = [];
    const anchorsOut = {};
    for (const I of F.ideas) {
      if (!/^[a-z]+\.[a-z_]+\.[a-z0-9_]+$/.test(I.id || '')) at(I, 'id must be <area>.<big>.<slug> in lower case');
      else if (!I.id.startsWith(`${a.key}.${I.big}.`)) at(I, `id does not start with ${a.key}.${I.big}.`);
      if (!bigs.has(I.big)) at(I, `unknown big idea "${I.big}"`);
      if (!KINDS.has(I.kind)) at(I, `kind must be one of ${[...KINDS].join(', ')}`);
      if (![1, 2, 3].includes(I.level)) at(I, 'level must be 1, 2 or 3');
      for (const f of ['name', 'idea', 'example']) if (!String(I[f] || '').trim()) at(I, `missing ${f}`);
      for (const n of I.needs || []) if (!all.has(n)) at(I, `needs unknown idea ${n}`);
      if ((I.prompts || []).length < 2) at(I, 'needs at least two prompts');
      const qs = new Set();
      (I.prompts || []).forEach((p, k) => {
        if (!String(p.q || '').trim() || !String(p.a || '').trim()) at(I, `prompt ${k + 1} needs q and a`);
        if (qs.has(p.q)) at(I, `prompt ${k + 1} repeats an earlier question`);
        qs.add(p.q);
        problems.push(...checkComputations(p.checks, `${a.key}: ${I.id}: prompt ${k + 1}`));
      });
      for (const an of I.anchors || []) {
        if (an.from === 'td') {
          const d = index.get(an.decl);
          if (!d) at(I, `td anchor ${an.decl} is not in mcp/index.json`);
          else if (d.trust !== 'kernel-checked') at(I, `td anchor ${an.decl} is ${d.trust}, not kernel-checked`);
          else anchorsOut[an.decl] = { from: 'td', type: d.type, file: d.file, line: d.line };
        } else if (an.from === 'mathlib') mathlib.push({ I, an });
        else at(I, `anchor ${an.decl}: from must be td or mathlib`);
      }
      if (!(I.anchors || []).length) warn.push(I.id);
    }
    if (mathlib.length && lean) {
      fs.mkdirSync(path.join(DIR, '.cache'), { recursive: true });
      const blocks = mathlib.map(({ an }, k) => ({ label: `m${k}`, code: `#check @${an.decl}` }));
      const r = checkLean(ROOT, { imports: F.imports || [], blocks }, { cacheFile: path.join(DIR, '.cache', `${a.key}.json`) });
      const bad = new Set();
      for (const p of r.problems) {
        const m = p.match(/^m(\d+):/);
        if (m) { const { I, an } = mathlib[+m[1]]; bad.add(+m[1]); at(I, `mathlib anchor ${an.decl} does not compile: ${p.replace(/^m\d+: /, '').slice(0, 160)}`); }
        else problems.push(`${a.key}: ${p.slice(0, 300)}`);
      }
      mathlib.forEach(({ an }, k) => {
        if (bad.has(k)) return;
        const out = (r.outputs[`m${k}`] || []).join('\n');
        anchorsOut[an.decl] = { from: 'mathlib', type: out.replace(/^@?\S+\s*:\s*/, '').replace(/\s+/g, ' ').trim() };
      });
    }
    // Statements of every anchor, for rendering; written per area so areas can be checked in parallel.
    if (lean) {
      fs.mkdirSync(path.join(DIR, 'anchors'), { recursive: true });
      fs.writeFileSync(path.join(DIR, 'anchors', `${a.key}.json`), JSON.stringify(Object.fromEntries(Object.entries(anchorsOut).sort()), null, 1) + '\n');
    }
  }
  const ic = findCycle(new Map([...all].map(([id, I]) => [id, I.needs || []])));
  if (ic.length) problems.push(`ideas form a cycle: ${ic.join(' → ')}`);

  const n = [...all.values()].filter((I) => !only || I.area === only).length;
  console.log(`${n} small ideas checked${lean ? '' : ' (mathlib anchors not compiled)'}; ${warn.length} without an anchor.`);
  if (problems.length) { console.log(`\n${problems.length} problem(s):\n- ${problems.join('\n- ')}`); process.exit(1); }
  console.log('OK');
}

function map() {
  const { areas, files } = loadAtlas();
  const out = ['# The atlas of mathematics', '', 'Generated by `node kb/tools/atlas.mjs map` from `areas.json` and `ideas/*.json`. Do not edit.', '',
    'Anchors: **td** = a kernel-checked theorem in this repository; **ml** = a theorem in mathlib.', '',
    '| Area | Big ideas | Small ideas | Anchored (td / ml) |', '|---|---|---|---|'];
  for (const a of areas) {
    const I = files[a.key].ideas;
    const td = I.filter((i) => i.anchors?.some((x) => x.from === 'td')).length;
    const ml = I.filter((i) => i.anchors?.some((x) => x.from === 'mathlib')).length;
    out.push(`| [${a.name}](#${a.key}) | ${a.big_ideas.length} | ${I.length} | ${I.filter((i) => i.anchors?.length).length} (${td} / ${ml}) |`);
  }
  for (const a of areas) {
    out.push('', `## ${a.name}`, `<a id="${a.key}"></a>`, '', `*${a.question}* ${a.summary}`);
    for (const b of a.big_ideas) {
      const I = files[a.key].ideas.filter((i) => i.big === b.key);
      out.push('', `### ${b.name}`, '', `${b.summary}${b.needs.length ? ` Comes after: ${b.needs.join(', ')}.` : ''}`, '');
      if (!I.length) { out.push('_No small ideas yet._'); continue; }
      out.push('| Small idea | Kind | Level | Anchors |', '|---|---|---|---|');
      for (const i of I) {
        const anc = (i.anchors || []).map((x) => `${x.from === 'td' ? 'td' : 'ml'} \`${x.decl}\``).join('<br>') || '·';
        out.push(`| **${i.name}**: ${i.idea.replace(/\|/g, '\\|')} | ${i.kind} | ${i.level} | ${anc} |`);
      }
    }
  }
  fs.writeFileSync(path.join(DIR, 'MAP.md'), out.join('\n') + '\n');
  console.log(`wrote ${path.relative(ROOT, path.join(DIR, 'MAP.md'))}`);
}

const cmd = process.argv[2];
if (cmd === 'check') check({ only: args.area, lean: !args['no-lean'] });
else if (cmd === 'map') map();
else { console.log('usage: atlas.mjs check [--area=KEY] [--no-lean] | map'); process.exit(cmd ? 1 : 0); }
