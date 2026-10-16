// One issue as semantic HTML, shared by the issue page, the front-page stream, the email and the board's
// previews; each context styles the classes itself.
//
// The issue is organised as a short learning arc:
//   opening      title, question, "In ten minutes" (what you will be able to do, and a time plan)
//   I. The idea  the mathematics; each new word is defined in a note where it is first used; worked example
//   II. In Lean  the same idea, formally: tutorial steps that compile, then the library's real theorem
//   III. Your turn  both exercises side by side (pencil, Lean); answers together, behind one reveal
//   Remember     today's words, mathematics and Lean, as a cheat sheet; then tomorrow
// G links glossary words in reader text; chip renders a theorem badge; lean renders Lean with Shiki.
import { esc } from '../lib/render.mjs';

const md = (s) => esc(s).replace(/`([^`]+)`/g, '<code>$1</code>').replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
const words = (s) => (String(s || '').match(/[\p{L}\p{N}]+/gu) || []).length;
const minutes = (n) => Math.max(1, Math.round(n / 190));
const ROMAN = ['I', 'II', 'III'];

/** Where each new word is first used: the index of the first section that mentions it (else 0). */
function firstUse(L, aliases) {
  const at = new Map();
  for (const t of L.terms || []) {
    const forms = [t.term, `${t.term}s`, ...(aliases?.(t.key) || [])].filter(Boolean).map((f) => f.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
    const re = new RegExp(`(^|[^\\p{L}])(${forms.join('|')})(?![\\p{L}])`, 'iu');
    const i = (L.sections || []).findIndex((s) => re.test(s.body));
    at.set(t.key, i < 0 ? 0 : i);
  }
  return at;
}

export function lessonBody(L, { G, chip, lean, number, dateLabel, unitTitle, showIssue = true, showHead = true, objectives = [], aliases = null, answers = '' }) {
  const T = L.lean;
  const ideaWords = words(L.recap) + (L.sections || []).reduce((n, s) => n + words(s.body), 0) + words(L.worked_example?.setup) + (L.worked_example?.steps || []).reduce((n, s) => n + words(s), 0) + (L.terms || []).reduce((n, t) => n + words(t.definition) + words(t.example), 0);
  const leanWords = T ? words(T.intro) + T.steps.reduce((n, s) => n + words(s.explain) + words(s.code), 0) + words(T.real_thing?.intro) + words(T.real_thing?.why_trust) + (T.real_thing?.decode || []).reduce((n, d) => n + words(d.reading), 0) : 0;
  const tryWords = words(L.exercise?.question) + words(L.exercise?.hint) + (T ? words(T.your_turn?.task) + words(T.your_turn?.hint) : 0);
  const parts = [['The idea', minutes(ideaWords)], ...(T ? [['In Lean', minutes(leanWords)]] : []), ['Your turn', minutes(tryWords)]];
  const at = firstUse(L, aliases);
  const notesFor = (i) => (L.terms || []).filter((t) => at.get(t.key) === i).map((t) =>
    `<aside class="l-note"><p class="l-note-term">${esc(t.term)}</p><p>${md(t.definition)}</p><p class="l-note-ex"><em>For example:</em> ${md(t.example)}</p></aside>`).join('');
  const partHead = (k, title, sub = '') => `<h2 class="l-part-h"><span class="l-part-no">${ROMAN[k]}</span><span class="l-part-t">${esc(title)}</span>${sub ? `<span class="l-part-sub">${esc(sub)}</span>` : ''}</h2>`;
  let k = 0;

  return `
${showHead ? `<p class="l-kicker">${showIssue ? `No. ${number} · ${esc(dateLabel)}${unitTitle ? ' · ' : ''}` : ''}${esc(unitTitle || '')}</p>
<h1 class="l-title">${esc(L.title)}</h1>
<p class="l-question">${esc(L.question)}</p>` : ''}

<div class="l-goals">
<p class="l-label">In ten minutes</p>
${objectives.length ? `<ul class="l-goal-list">${objectives.map((o) => `<li>${esc(o)}</li>`).join('')}</ul>` : ''}
<p class="l-plan">${parts.map(([t, m], i) => `<span><b>${ROMAN[i]}.</b> ${esc(t)} <span class="l-min">· ${m} min</span></span>`).join('')}</p>
</div>

<section class="l-part l-part-idea">
${partHead(k++, 'The idea')}
<div class="l-recap">${G(L.recap)}</div>
${L.sections.map((s, i) => `<h3 class="l-h2">${esc(s.heading)}</h3>\n${notesFor(i)}<p class="l-p">${G(s.body)}</p>`).join('\n')}
<div class="l-example">
<p class="l-label">Worked example</p>
<p class="l-p">${G(L.worked_example.setup)}</p>
<ol class="l-steps">${L.worked_example.steps.map((x) => `<li>${G(x)}</li>`).join('')}</ol>
</div>
</section>

${T ? `<section class="l-part l-part-lean">
${partHead(k++, 'In Lean', T.idea)}
<p class="l-p">${G(T.intro)}</p>
<ol class="l-lean-steps">${T.steps.map((st) => `<li><p class="l-p">${G(st.explain)}</p>${lean(st.code)}${st.lean_says ? `<p class="l-says"><span class="l-label">Lean replies</span><code>${esc(st.lean_says)}</code></p>` : ''}</li>`).join('')}</ol>
<div class="l-real"><p class="l-label">The real thing</p>
<p class="l-p">${G(T.real_thing.intro)}</p>
<table class="l-decode" role="presentation">
${T.real_thing.decode.map((d) => `<tr><td class="l-code">${lean(d.code)}</td><td class="l-reading">${G(d.reading)}</td></tr>`).join('\n')}
</table>
<p class="l-p l-trust">${G(T.real_thing.why_trust)}</p>
<p class="l-chip">${chip(T.real_thing.decl)}</p></div>
</section>` : ''}

<section class="l-part l-part-try">
${partHead(k++, 'Your turn')}
<div class="l-ex-grid">
<div class="l-exercise"><p class="l-label">With pencil</p><p class="l-p">${G(L.exercise.question)}</p><p class="l-hint"><span class="l-label">Hint</span> ${md(L.exercise.hint)}</p></div>
${T ? `<div class="l-exercise l-exercise-lean"><p class="l-label">In Lean</p><p class="l-p">${G(T.your_turn.task)}</p><p class="l-hint"><span class="l-label">Hint</span> ${md(T.your_turn.hint)}</p></div>` : ''}
</div>
${answers}
</section>

<div class="l-remember">
<p class="l-label">Remember</p>
<div class="l-rem-grid">
${(L.terms || []).length ? `<div><p class="l-rem-h">Words</p><dl>${L.terms.map((t) => `<dt>${esc(t.term)}</dt><dd>${md(t.definition.split(/(?<=[.!?])\s+/)[0])}</dd>`).join('')}</dl></div>` : ''}
${T?.new?.length ? `<div><p class="l-rem-h">Lean</p><dl>${T.new.map((w) => `<dt><code>${esc(w.token)}</code></dt><dd>${md(w.meaning)}</dd>`).join('')}</dl></div>` : ''}
</div>
</div>

<div class="l-next"><p class="l-label">Tomorrow</p><p class="l-p">${G(L.next)}</p></div>`;
}

/** Both answers together: the pencil exercise and the Lean exercise. */
export const lessonAnswer = (L, G, lean) => `<div class="l-answer">
<div class="l-ans"><p class="l-label">With pencil</p><p class="l-p">${G(L.exercise.answer)}</p></div>
${L.lean?.your_turn?.solution && lean ? `<div class="l-ans"><p class="l-label">In Lean, one solution</p>${lean(L.lean.your_turn.solution)}</div>` : ''}
</div>`;
