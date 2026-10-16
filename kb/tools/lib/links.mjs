// Link check over the generated site: every relative href/src must resolve to a file inside it.
import fs from 'node:fs';
import path from 'node:path';

export function checkLinks(siteDir, { skipDirs = ['pagefind', 'assets'] } = {}) {
  const files = [];
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) { if (!skipDirs.includes(e.name)) walk(p); } else if (p.endsWith('.html')) files.push(p);
    }
  };
  walk(siteDir);
  const broken = [];
  let total = 0;
  for (const f of files) {
    const html = fs.readFileSync(f, 'utf8');
    for (const m of html.matchAll(/(?:href|src)="([^"#?]*)[^"]*"/g)) {
      const u = decodeURIComponent(m[1]);
      if (!u || /^(https?:|mailto:|data:|javascript:)/.test(u)) continue;
      total++;
      const target = path.resolve(path.dirname(f), u);
      const inside = target.startsWith(path.resolve(siteDir) + path.sep) || target === path.resolve(siteDir);
      const exists = fs.existsSync(target) && (fs.statSync(target).isFile() || fs.existsSync(path.join(target, 'index.html')));
      if (!inside || !exists) broken.push({ page: path.relative(siteDir, f), href: m[1], reason: inside ? 'missing' : 'outside the site' });
    }
  }
  return { pages: files.length, links: total, broken };
}
