// Link glossary words in beginner text: the first use of each defined word in an issue (or page)
// becomes a link to its glossary entry. Input is plain text (beginner fields carry no code); output
// is HTML. `used` is shared across a page so a word is linked once.
import { esc } from './render.mjs';

export function termPatterns(glossary, curriculumByKey) {
  const pats = [];
  for (const [key, entry] of glossary) {
    const t = curriculumByKey.get(key);
    const forms = new Set([entry.term, `${entry.term}s`, ...(t?.aliases || [])].filter((f) => f && f.length > 1));
    for (const f of forms) pats.push({ key, re: new RegExp(`(^|[^\\p{L}\\p{N}-])(${f.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')})(?![\\p{L}\\p{N}-])`, 'iu'), len: f.length });
  }
  return pats.sort((a, b) => b.len - a.len);
}

/** text → HTML with the first unused occurrence of each word linked (bold and code spans handled too). */
export function linkTerms(text, patterns, href, used) {
  let s = esc(text);
  const slots = [];
  for (const p of patterns) {
    if (used.has(p.key)) continue;
    const m = s.match(p.re);
    if (!m) continue;
    const i = m.index + m[1].length;
    slots.push(`<a class="gloss" href="${href(p.key)}" title="Glossary: ${esc(m[2])}">${m[2]}</a>`);
    s = s.slice(0, i) + `\u0000${slots.length - 1}\u0000` + s.slice(i + m[2].length);
    used.add(p.key);
  }
  s = s.replace(/`([^`]+)`/g, '<code>$1</code>').replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
  return s.replace(/\u0000(\d+)\u0000/g, (_, k) => slots[+k]);
}
