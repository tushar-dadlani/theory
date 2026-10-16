// The daily email: today's published lesson. Email-safe (no script), about 640 px, light and dark.
// Links go to the KB (relative, or --base-url absolute). A Markdown edition is produced alongside.
import { lean, esc } from '../lib/render.mjs';
import { declSlug } from './site.mjs';
import { termPatterns, linkTerms } from '../lib/glossary-link.mjs';
import { lessonBody, lessonAnswer } from './lesson.mjs';

const longDate = (d) => new Date(d + 'T12:00:00Z').toLocaleDateString('en-GB', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' });
const short = (n) => n.replace(/^TDLean\./, '');

export async function renderNewsletter(model, { baseUrl = null } = {}) {
  const { ix, date, season, schedule } = model;
  const L = model.todayLesson;
  const kb = (rel) => (baseUrl ? baseUrl.replace(/\/$/, '') + '/' + rel : '../' + rel);
  const pats = termPatterns(model.glossary, model.curriculumByKey);
  const used = new Set((L?.terms || []).map((t) => t.key)); // today's own words are defined in their box, not linked
  const G = (t) => linkTerms(t || '', pats, (k) => kb(`glossary/${k}.html`), used);
  const chip = (n) => { const d = ix.byName.get(n); const ok = d?.trust === 'kernel-checked'; return `<a class="chip" href="${kb(`decl/${declSlug(n)}.html`)}"><span class="${ok ? 'ok' : 'bad'}">${ok ? '✓' : '✕'}</span>${esc(short(n))}</a>`; };
  const number = L ? model.lessonNumber(L.id) : 0;
  const unitTitle = L ? season.units.find((u) => u.id === L.entry.unit).title : '';
  const next = season.order.find((l) => (schedule.lessons[l.id]?.date || '') > date);
  const nextDate = next ? schedule.lessons[next.id]?.date : null;

  const html = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light dark"><meta name="supported-color-schemes" content="light dark">
<title>${L ? `${esc(L.title)} · 10 min math No. ${number}` : '10 min math'}</title>
<style>
@font-face{font-family:Newsreader;font-weight:400;src:url(${kb('assets/fonts/newsreader-latin-400-normal.woff2')}) format('woff2')}
@font-face{font-family:Newsreader;font-weight:400;font-style:italic;src:url(${kb('assets/fonts/newsreader-latin-400-italic.woff2')}) format('woff2')}
@font-face{font-family:Newsreader;font-weight:500;src:url(${kb('assets/fonts/newsreader-latin-500-normal.woff2')}) format('woff2')}
@font-face{font-family:Newsreader;font-weight:600;src:url(${kb('assets/fonts/newsreader-latin-600-normal.woff2')}) format('woff2')}
body{margin:0;background:#efe9db;color:#1b1a17;-webkit-text-size-adjust:100%}
.paper{max-width:640px;margin:0 auto;background:#fbf8f1;padding:34px 40px 44px;overflow-wrap:break-word}
.nameplate,.l-title,.l-question,.l-h2,.l-p,.l-steps,.l-term,.l-recap{font-family:Newsreader,'Iowan Old Style',Georgia,'Times New Roman',serif}
.top,.dateline,.l-kicker,.l-label,.foot,.l-hint{font-family:Inter,-apple-system,'Segoe UI',Roboto,Helvetica,Arial,sans-serif}
a{color:#b5371b;text-decoration:underline;text-underline-offset:3px}
code{font-family:'JetBrains Mono',ui-monospace,Menlo,Consolas,monospace;font-size:.8em;background:#f3eee2;border-radius:2px;padding:0 4px}
.top{display:flex;justify-content:space-between;font-size:10.5px;font-weight:600;letter-spacing:.12em;text-transform:uppercase;color:#8a8984}
.nameplate{text-align:center;font-size:44px;line-height:1;font-weight:600;letter-spacing:-.02em;margin:18px 0 14px}
.nameplate em{font-weight:400}
.rule2{border-top:3px double #141413}
.dateline{text-align:center;font-size:11px;font-weight:500;letter-spacing:.14em;text-transform:uppercase;color:#5c5b56;padding:10px 0;border-bottom:1px solid #141413}
.progress{margin:10px 0 0;height:4px;background:#e9e6dd;border-radius:2px;overflow:hidden}.progress i{display:block;height:100%;background:#1c5cab}
.l-kicker{font-size:10.5px;font-weight:700;letter-spacing:.14em;text-transform:uppercase;color:#b5371b;margin:30px 0 8px;text-align:center}
.l-title{font-size:40px;line-height:1.06;letter-spacing:-.025em;font-weight:500;margin:0 0 10px;text-align:center}
.l-question{font-size:21px;line-height:1.4;font-style:italic;color:#57544c;margin:0 0 22px;text-align:center}
.l-label{font-size:10px;font-weight:700;letter-spacing:.12em;text-transform:uppercase;color:#8a8984;margin:0 6px 6px 0}
p.l-label{display:block;margin:0 0 8px}
.l-recap{font-size:16.5px;line-height:1.6;color:#57544c;font-style:italic;padding:0 0 0 16px;border-left:2px solid #b5371b;margin:0 0 6px}
.l-h2{font-size:24px;line-height:1.2;font-weight:500;letter-spacing:-.01em;margin:28px 0 8px}
.l-p{font-size:17.5px;line-height:1.62;color:#1f1f1d;margin:0 0 12px}
.l-steps{font-size:17px;line-height:1.6;margin:4px 0 0;padding-left:24px}.l-steps li{padding:2px 0}
.l-example,.l-library,.l-exercise{margin:32px 0 0;padding:16px 20px 10px}
.l-example{border-top:1px solid #1b1a17;border-bottom:1px solid #1b1a17;padding-left:0;padding-right:0}
.l-library{background:#f3eee2}
.l-decode{width:100%;border-collapse:collapse;margin:6px 0 14px}
.l-decode td{vertical-align:top;padding:9px 0;border-top:1px solid #cbc2ad}
.l-decode .l-code{width:52%;padding-right:14px}
.l-decode .l-reading{font-family:Newsreader,Georgia,serif;font-size:16.5px;line-height:1.5}
.shiki{background:transparent!important;margin:0;padding:0;font-size:12px;line-height:1.5;white-space:pre-wrap;word-break:break-word}
.shiki code{background:none;padding:0;font-size:inherit}
.l-trust{font-size:16px}
.chip{display:inline-block;font-size:11.5px;padding:2px 8px;border-radius:2px;background:#fbf8f1;text-decoration:none;color:#141413;font-family:'JetBrains Mono',ui-monospace,monospace;overflow-wrap:anywhere}
.chip .ok{color:#0a8a0a;font-family:Inter,Helvetica,Arial,sans-serif;font-weight:700;margin-right:5px}
.l-words{margin:32px 0 0;border-top:3px double #1b1a17;padding-top:12px}
.l-word{padding:6px 0 2px}.l-word+.l-word{border-top:1px solid #e3dccb;padding-top:12px}
.l-term{font-size:25px;font-weight:600;font-variant:small-caps;letter-spacing:.03em;margin:0 0 6px}
.l-ex{font-size:16px;color:#3d3c39}
.l-exercise{border:1px solid #1b1a17}
.l-hint{font-size:13px;line-height:1.55;color:#5c5b56;margin:0 0 10px}
.l-lean{margin:36px 0 0;padding-top:12px;border-top:3px double #1b1a17}.l-lean-steps{padding-left:20px;margin:6px 0 0}.l-lean-steps li{padding:2px 0 6px}.l-lean-steps li::marker{color:#b5371b;font-family:Georgia,serif;font-style:italic}.l-lean-steps .shiki{background:#f3eee2!important;padding:8px 10px;margin:2px 0 6px}.l-says{font-family:Inter,Helvetica,Arial,sans-serif;font-size:13px;color:#57544c;margin:0 0 8px}.l-lean-words{margin:16px 0 0;padding:10px 0 4px;border-top:1px solid #cbc2ad;border-bottom:1px solid #cbc2ad}.l-lean-words dl{margin:4px 0 6px}.l-lean-words dt{float:left;clear:left;min-width:84px;margin-right:12px}.l-lean-words dd{margin:0 0 6px 96px;font-family:Newsreader,Georgia,serif;font-size:16px;color:#57544c}.l-real{background:#f3eee2;padding:14px 18px 6px;margin:20px 0 0}.l-your-turn{margin:20px 0 0;border:1px solid #1b1a17;padding:14px 18px 6px}.l-answer .shiki{background:#f3eee2!important;padding:8px 10px}
.l-goals{margin:6px 0 0;padding:14px 18px 10px;border:1px solid #cbc2ad}.l-goal-list{margin:4px 0 10px;padding-left:20px;font-family:Newsreader,Georgia,serif;font-size:17px;line-height:1.5}.l-plan{margin:0;padding-top:8px;border-top:1px solid #e3dccb;font-family:Inter,Helvetica,Arial,sans-serif;font-size:13px;color:#57544c}.l-plan>span{margin-right:16px;white-space:nowrap}.l-plan b{color:#b5371b;font-family:Georgia,serif;font-style:italic}.l-min{color:#8c877b}.l-part{margin-top:40px}.l-part-h{border-top:3px double #1b1a17;padding-top:10px;margin:0 0 12px;font-weight:500}.l-part-no{font-family:Newsreader,Georgia,serif;font-style:italic;font-size:30px;color:#b5371b;margin-right:12px}.l-part-t{font-family:Newsreader,Georgia,serif;font-size:25px}.l-part-sub{display:block;font-family:Newsreader,Georgia,serif;font-style:italic;font-size:16px;color:#57544c;margin-top:4px}h3.l-h2{font-size:22px;margin:26px 0 8px}.l-note{margin:8px 0 14px;padding:10px 14px 4px;background:#f3eee2;border-left:3px solid #b5371b;font-family:Newsreader,Georgia,serif;font-size:15.5px;line-height:1.5}.l-note p{margin:0 0 6px}.l-note-term{font-weight:600;font-variant:small-caps;letter-spacing:.04em;color:#8f2a13}.l-note-ex{color:#57544c}.l-ex-grid .l-exercise{margin:14px 0 0;padding:14px 18px 6px;border:1px solid #1b1a17}.l-exercise-lean{border-style:dashed!important}.l-remember{margin:36px 0 0;padding:14px 18px 6px;background:#f3eee2}.l-rem-h{font-family:Inter,Helvetica,Arial,sans-serif;font-size:11px;font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:#b5371b;margin:6px 0 4px}.l-remember dl{margin:0 0 8px}.l-remember dt{font-family:Newsreader,Georgia,serif;font-weight:600;font-size:16px;margin-top:6px}.l-remember dd{margin:0;font-family:Newsreader,Georgia,serif;font-size:15px;color:#57544c}.l-ans{border-top:1px solid #cbc2ad;padding-top:8px;margin-top:10px}
.l-next{margin:30px 0 0;padding-top:12px;border-top:1px solid #cbc2ad}.l-next .l-p{font-style:italic;color:#57544c}
.l-answer{margin:34px 0 0;padding-top:12px;border-top:3px double #1b1a17}
a.gloss{color:inherit;text-decoration:underline;text-decoration-style:dotted;text-decoration-color:#b5371b;text-underline-offset:4px}
.foot{margin-top:34px;padding-top:14px;border-top:3px double #141413;font-size:11.5px;line-height:1.6;color:#8a8984;text-align:center}
.foot a{color:#5c5b56;text-decoration:underline}
@media (max-width:600px){.paper{padding:24px 18px 32px}.nameplate{font-size:32px}.l-title{font-size:30px}.l-decode td{display:block;width:auto!important;padding:4px 0}.l-decode .l-reading{border-top:0;padding-bottom:10px}}
@media (prefers-color-scheme:dark){
 body{background:#0d0c09;color:#efe9dc}.paper{background:#15130f}.rule2,.foot,.l-words{border-color:#f0efec}.dateline{border-color:#f0efec;color:#c3c2b7}
 .l-question,.l-recap,.l-ex{color:#dddcd5}.l-p,.l-steps{color:#e8e7e1}.l-library{background:#1e1b16}.l-decode td,.l-word+.l-word,.l-next{border-color:#463f33}.l-example,.l-answer,.l-exercise,.l-words{border-color:#efe9dc}.l-recap{border-left-color:#f0896b}
 .l-kicker,a{color:#f0896b}.chip{background:#262624;color:#f0efec}.chip .ok{color:#0ca30c}code{background:#262624}.progress{background:#2c2c2a}.progress i{background:#86b6ef}
 .shiki,.shiki span{color:var(--shiki-dark)!important;background-color:transparent!important}.l-hint{color:#b4b3ab}.l-exercise{border-color:#8f8e88}.l-next,.l-answer{border-color:#33332f}a.gloss{text-decoration-color:#f0896b}.l-goals{border-color:#463f33}.l-note,.l-remember{background:#1e1b16}.l-note-term{color:#f6ab95}.l-ex-grid .l-exercise,.l-part-h{border-color:#efe9dc}
}
</style></head><body><div class="paper">
<div class="top"><span>About ten minutes</span><span><a href="${kb('issues/index.html')}" style="color:inherit">All issues →</a></span></div>
<div class="nameplate">10 min <em>math</em></div>
<div class="rule2"></div>
<div class="dateline">${L ? `No. ${number} · ` : ''}${esc(longDate(date))}</div>

${L ? lessonBody(L, { G, chip, lean, number, dateLabel: longDate(date), unitTitle, showIssue: false, objectives: L.entry.objectives || [], aliases: (k) => model.curriculumByKey.get(k)?.aliases || [] }) + `<p class="l-label" style="margin-top:34px">Answers</p>` + lessonAnswer(L, G, lean)
    : `<p class="l-kicker">Nothing today</p><p class="l-p">${next ? `Next: <strong>${esc(next.title)}</strong>, on ${esc(longDate(nextDate))}.` : 'More soon.'}</p>`}

<div class="foot">Every theorem in this issue was checked by the Lean kernel, and every number in it was recomputed before it was published.<br>
<a href="${kb(L ? `issues/${number}.html` : 'issues/index.html')}">Read on the web</a> · <a href="${kb('issues/index.html')}">All issues</a> · <a href="${kb('glossary/index.html')}">Words so far (${model.glossary.size})</a></div>
</div></body></html>`;

  const mdOut = L ? `# ${L.title}

*No. ${number} · ${longDate(date)} · ${unitTitle}*

**${L.question}**

> ${L.recap}

${L.sections.map((s) => `## ${s.heading}\n\n${s.body}`).join('\n\n')}

## Worked example

${L.worked_example.setup}

${L.worked_example.steps.map((x, i) => `${i + 1}. ${x}`).join('\n')}

## Learn Lean: ${L.lean.idea}

${L.lean.intro}

${L.lean.steps.map((st, i) => `${i + 1}. ${st.explain}\n\n   \`\`\`lean\n${st.code.split('\n').map((x) => '   ' + x).join('\n')}\n   \`\`\`${st.lean_says ? `\n\n   Lean replies: \`${st.lean_says}\`` : ''}`).join('\n\n')}

**New in Lean:** ${L.lean.new.map((w) => `\`${w.token}\` ${w.meaning}`).join(' · ')}

**The real thing.** ${L.lean.real_thing.intro}

| Lean | Read it as |
|---|---|
${L.lean.real_thing.decode.map((d) => `| \`${d.code.replace(/\|/g, '\\|')}\` | ${d.reading} |`).join('\n')}

**Your turn in Lean.** ${L.lean.your_turn.task} *Hint:* ${L.lean.your_turn.hint}

${(L.terms || []).map((t) => `## New word: *${t.term}*\n\n${t.definition}\n\n*Example.* ${t.example}`).join('\n\n')}

## Try it

${L.exercise.question}

*Hint:* ${L.exercise.hint}

## Tomorrow

${L.next}

---

**Answer.** ${L.exercise.answer}

**Your turn in Lean, one solution:**

\`\`\`lean
${L.lean.your_turn.solution}
\`\`\`
` : `# 10 min math\n\nNothing today.\n`;
  return { html, md: mdOut };
}
