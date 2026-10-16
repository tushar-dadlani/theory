#!/usr/bin/env node
// Build the knowledge base (kb/site/) and the day's newsletter.
//   node kb/tools/build.mjs [--date=YYYY-MM-DD] [--no-search] [--strict] [--base-url=https://…]
// Model (lib/model.mjs) → renderers (render/site.mjs, render/newsletter.mjs) → link check.
// Fails if a record or editorial claims a trust label the index does not confirm (editorial: only
// with --strict), or if any page links outside the site or to a missing page.
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { buildModel, persist, VerificationError } from './lib/model.mjs';
import { initRender } from './lib/render.mjs';
import { checkLinks } from './lib/links.mjs';
import { renderSite } from './render/site.mjs';
import { renderNewsletter } from './render/newsletter.mjs';

const TOOLS = path.dirname(fileURLToPath(import.meta.url));
const KB = path.resolve(TOOLS, '..');
const ROOT = path.resolve(KB, '..');
const OUT = path.join(KB, 'site');
const arg = (k) => process.argv.find((a) => a.startsWith(`--${k}=`))?.split('=').slice(1).join('=');
const DATE = arg('date') || new Date().toISOString().slice(0, 10);
const SEARCH = !process.argv.includes('--no-search');

let model;
try {
  model = buildModel({ root: ROOT, date: DATE, strict: process.argv.includes('--strict') });
} catch (e) {
  if (e instanceof VerificationError) { console.error(e.message); process.exit(1); }
  throw e;
}
persist(model);
await initRender();

// Declaration pages are regenerated from scratch each build, so stale ones never linger.
for (const d of ['decl', 'issues', 'course', 'glossary', 'concepts', 'discoveries']) fs.rmSync(path.join(OUT, d), { recursive: true, force: true });
// Emails for dates after this build's date are previews from another run; drop them.
if (fs.existsSync(path.join(OUT, 'newsletter'))) for (const f of fs.readdirSync(path.join(OUT, 'newsletter'))) if (/^\d{4}-\d\d-\d\d\.html$/.test(f) && f.slice(0, 10) > DATE) fs.rmSync(path.join(OUT, 'newsletter', f));
const write = (rel, s) => { const p = path.join(OUT, rel); fs.mkdirSync(path.dirname(p), { recursive: true }); fs.writeFileSync(p, s); };

const { declPages } = await renderSite(model, { outDir: OUT, write, search: SEARCH });
const issue = await renderNewsletter(model, { baseUrl: arg('base-url') || null });
write(`newsletter/${DATE}.html`, issue.html);
fs.mkdirSync(path.join(KB, 'newsletter'), { recursive: true });
fs.writeFileSync(path.join(KB, 'newsletter', `${DATE}.md`), issue.md);

// ── Assets ──
const NM = path.join(TOOLS, 'node_modules');
const cp = (from, to) => { fs.mkdirSync(path.dirname(path.join(OUT, to)), { recursive: true }); fs.cpSync(from, path.join(OUT, to), { recursive: true }); };
cp(path.join(TOOLS, 'assets/kb.css'), 'assets/kb.css');
cp(path.join(TOOLS, 'assets/board.css'), 'assets/board.css');
cp(path.join(TOOLS, 'assets/web.js'), 'assets/web.js');
cp(path.join(NM, 'katex/dist/katex.min.css'), 'assets/katex/katex.min.css');
cp(path.join(NM, 'katex/dist/fonts'), 'assets/katex/fonts');
cp(path.join(NM, 'cytoscape/dist/cytoscape.min.js'), 'assets/vendor/cytoscape.min.js');
cp(path.join(NM, 'layout-base/layout-base.js'), 'assets/vendor/layout-base.js');
cp(path.join(NM, 'cose-base/cose-base.js'), 'assets/vendor/cose-base.js');
cp(path.join(NM, 'cytoscape-fcose/cytoscape-fcose.js'), 'assets/vendor/cytoscape-fcose.js');
for (const w of [400, 600, 700]) cp(path.join(NM, `@fontsource/inter/files/inter-latin-${w}-normal.woff2`), `assets/fonts/inter-latin-${w}-normal.woff2`);
for (const f of ['400-normal', '400-italic', '500-normal', '600-normal']) cp(path.join(NM, `@fontsource/newsreader/files/newsreader-latin-${f}.woff2`), `assets/fonts/newsreader-latin-${f}.woff2`);
cp(path.join(NM, '@fontsource/jetbrains-mono/files/jetbrains-mono-latin-400-normal.woff2'), 'assets/fonts/jetbrains-mono-latin-400-normal.woff2');

// ── Palette check (dataviz validator), when available ──
const VALIDATOR = process.env.DATAVIZ_VALIDATOR;
if (VALIDATOR && fs.existsSync(VALIDATOR)) {
  for (const [mode, pal] of [['light', '#2a78d6,#eb6834'], ['dark', '#3987e5,#d95926']]) {
    const out = execFileSync('node', [VALIDATOR, pal, '--mode', mode], { encoding: 'utf8' });
    if (/\[FAIL\]/.test(out)) { console.error(out); process.exit(1); }
  }
}

// ── Links ──
const links = checkLinks(OUT);
if (links.broken.length) {
  const sample = links.broken.slice(0, 15).map((b) => `${b.page}: ${b.href} (${b.reason})`);
  console.error(`Broken links: ${links.broken.length} of ${links.links}\n  ${sample.join('\n  ')}`);
  process.exit(1);
}

if (SEARCH) execFileSync(path.join(NM, '.bin/pagefind'), ['--site', OUT, '--glob', '{index,search,concepts/**/*,discoveries/**/*,decl/**/*,ladders,queue}.html'], { stdio: 'ignore' });

const s = model.snap;
console.log(`kb ${DATE}: ${s.bridges} bridges, ${s.concepts} concepts, ${model.discoveries.length} discoveries, ${model.gaps.length} queue targets, ${declPages} declaration pages; ${model.fresh.length} new (${model.diffNote})${model.editorial ? '; editorial included' : ''}`);
console.log(`  links: ${links.links} checked across ${links.pages} pages, 0 broken`);
console.log(`  site → kb/site/index.html · issue → kb/site/newsletter/${DATE}.html, kb/newsletter/${DATE}.md`);
