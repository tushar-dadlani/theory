// Parse lean/TDLean/Spectral/DICTIONARY.md into bridge rows.
// Each table row: | Coq | mathlib | bridge | status |. Rows before "Wave 2 additions" are wave 1.
import fs from 'node:fs';

const cells = (line) =>
  line.replace(/\\\|/g, '\u0000').split('|').slice(1, -1).map((c) => c.replace(/\u0000/g, '|').trim());

const ticks = (s) => [...s.matchAll(/`([^`]+)`/g)].map((m) => m[1]);

// Status vocabulary of the dictionary: exact | cond | one-way. Free text is classified conservatively.
export function classifyStatus(raw) {
  const s = raw.toLowerCase();
  if (/one-way|only the|lower bound only|upper bound only|⇐|⇒ only|\bonly\b.*direction/.test(s)) return 'one-way';
  if (/^exact(\s*\(kernel-checked\))?\s*[.;]?\s*$/.test(s) || /^exact[;,]\s*(unconditional|incl)/.test(s)) return 'exact';
  if (/^exact\b/.test(s) && !/\b(for|when|if|real|cond|on|under)\b/.test(s)) return 'exact';
  return 'cond';
}

export function parseDictionary(path) {
  const lines = fs.readFileSync(path, 'utf8').split('\n');
  let wave = 1, section = '';
  const rows = [];
  lines.forEach((line, i) => {
    const h = line.match(/^## (.*)$/);
    if (h) {
      section = h[1];
      const w = section.match(/^Wave (\d+) additions/);
      if (w) wave = +w[1];
      return;
    }
    if (!line.startsWith('|') || /^\|\s*-/.test(line)) return;
    const c = cells(line);
    if (c.length < 4 || /^(Coq|Rocq)\b/.test(c[0])) return;
    // ″ (ditto) repeats the cell above.
    const prev = rows[rows.length - 1];
    if (prev && prev.section === section) {
      if (/^[″"]$/.test(c[0])) c[0] = prev.coq;
      if (/^[″"]$/.test(c[1])) c[1] = prev.mathlib;
    }
    const names = ticks(c[2]).flatMap((t) => t.split(/\s*[,/…]\s*|\s+/)).filter((t) => /^[A-Za-z_][\w.'₀-₉]*$/.test(t));
    rows.push({ line: i + 1, wave, section, coq: c[0], mathlib: c[1], bridgeText: c[2], names, statusRaw: c[3], status: classifyStatus(c[3]) });
  });
  return rows;
}
