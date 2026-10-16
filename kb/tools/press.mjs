#!/usr/bin/env node
// The managing editor's desk.
//
//   node kb/tools/press.mjs status                         the calendar: date, stage, title
//   node kb/tools/press.mjs schedule --start=YYYY-MM-DD [--cadence=daily|weekdays]
//   node kb/tools/press.mjs due [--date=…] [--lead=3]      lessons to draft now (date within the lead time)
//   node kb/tools/press.mjs check <id>                     fact-check + copy desk on a draft → checked
//   node kb/tools/press.mjs approve <id> [--by=name]       editor's sign-off → approved
//   node kb/tools/press.mjs publish [--date=…] [--auto-approve]
//                                                          lessons dated on or before --date go to press
//   node kb/tools/press.mjs board [--port=8790]            the editorial board (local web page)
//   node kb/tools/press.mjs run [--date=…] [--lead=3] [--auto-approve]
//                                                          the daily cycle: draft what is due (writer agent),
//                                                          check, publish today's, build the site and issue
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { loadIndex } from './lib/web.mjs';
import { STAGES, paths, loadSeason, loadSchedule, saveSchedule, setStage, planCalendar, draftOf, checkDraft, publishDue } from './lib/press.mjs';

const TOOLS = path.dirname(fileURLToPath(import.meta.url));
const KB = path.resolve(TOOLS, '..');
const ROOT = path.resolve(KB, '..');
const [cmd, id] = process.argv.slice(2).filter((a) => !a.startsWith('--'));
const arg = (k) => process.argv.find((a) => a.startsWith(`--${k}=`))?.split('=').slice(1).join('=');
const flag = (k) => process.argv.includes(`--${k}`);
const TODAY = arg('date') || new Date().toISOString().slice(0, 10);
const addDays = (d, n) => new Date(Date.parse(d + 'T12:00:00Z') + n * 864e5).toISOString().slice(0, 10);

const season = loadSeason(KB);
const sch = loadSchedule(KB);
const P = paths(KB);
fs.mkdirSync(P.drafts, { recursive: true });
fs.mkdirSync(P.lessons, { recursive: true });

let IX = null;
const ix = () => (IX ||= loadIndex(ROOT));
const runCheck = (lid) => checkDraft(KB, ix(), season, sch, lid);
const publish = (date, auto) => publishDue(KB, ix(), season, sch, date, { autoApprove: auto });

switch (cmd) {
  case 'schedule': {
    const start = arg('start');
    if (!start) { console.error('--start=YYYY-MM-DD is required'); process.exit(1); }
    planCalendar(season, sch, start, arg('cadence'));
    saveSchedule(KB, sch);
    const last = season.order[season.order.length - 1];
    console.log(`${season.order.length} lessons scheduled, ${start} to ${sch.lessons[last.id].date} (${sch.cadence}).`);
    break;
  }
  case 'status': {
    const counts = Object.fromEntries(STAGES.map((s) => [s, 0]));
    let unit = '';
    for (const l of season.order) {
      const e = sch.lessons[l.id] || {};
      counts[e.status || 'commissioned']++;
      if (l.unit !== unit) { unit = l.unit; console.log(`\n${l.unit} · ${l.unitTitle}`); }
      const mark = e.date === TODAY ? ' ← today' : '';
      console.log(`  ${e.date || '          '}  ${(e.status || 'unscheduled').padEnd(12)} ${l.id}  ${l.title}${mark}`);
    }
    console.log(`\n${Object.entries(counts).map(([s, n]) => `${n} ${s}`).join(' · ')}`);
    break;
  }
  case 'due': {
    const lead = Number(arg('lead') || 3);
    const due = season.order.filter((l) => { const e = sch.lessons[l.id]; return e && ['commissioned', 'drafted'].includes(e.status) && e.date <= addDays(TODAY, lead); });
    console.log(due.map((l) => `${l.id}\t${sch.lessons[l.id].date}\t${sch.lessons[l.id].status}\t${l.title}`).join('\n') || 'Nothing due.');
    break;
  }
  case 'check': {
    const r = runCheck(id);
    if (r.ok) { if (['commissioned', 'drafted'].includes(sch.lessons[id].status)) setStage(sch, id, 'checked', 'fact-checker'); saveSchedule(KB, sch); console.log(`${id}: checked.`); }
    else { if (sch.lessons[id].status === 'commissioned' && draftOf(KB, id)) setStage(sch, id, 'drafted', 'writer'); saveSchedule(KB, sch); console.log(`${id}: ${r.problems.length} problems\n- ${r.problems.join('\n- ')}`); process.exit(1); }
    break;
  }
  case 'approve': {
    if (sch.lessons[id]?.status !== 'checked') { console.error(`${id} is ${sch.lessons[id]?.status}; only checked lessons can be approved`); process.exit(1); }
    setStage(sch, id, 'approved', arg('by') || 'editor');
    saveSchedule(KB, sch);
    console.log(`${id}: approved.`);
    break;
  }
  case 'publish': {
    console.log(publish(TODAY, flag('auto-approve')).join('\n') || 'Nothing to publish.');
    break;
  }
  case 'run': {
    const lead = Number(arg('lead') || 3);
    const due = season.order.filter((l) => { const e = sch.lessons[l.id]; return e && ['commissioned', 'drafted'].includes(e.status) && e.date <= addDays(TODAY, lead); });
    for (const l of due) {
      console.log(`writer: drafting ${l.id} (${sch.lessons[l.id].date})…`);
      const w = spawnSync('node', [path.join(TOOLS, 'writer.ts'), l.id], { stdio: 'inherit' });
      if (w.status !== 0) { console.log(`writer: no accepted draft for ${l.id}`); continue; }
      setStage(sch, l.id, 'drafted', 'writer');
      const r = runCheck(l.id);
      if (r.ok) setStage(sch, l.id, 'checked', 'fact-checker'); else console.log(`${l.id}: ${r.problems.join('; ')}`);
      saveSchedule(KB, sch);
    }
    console.log(publish(TODAY, flag('auto-approve')).join('\n') || 'Nothing to publish today.');
    execFileSync('node', [path.join(TOOLS, 'build.mjs'), `--date=${TODAY}`], { stdio: 'inherit' });
    break;
  }
  case 'board': {
    const { startBoard } = await import('./board.mjs');
    await startBoard({ KB, ROOT, port: Number(arg('port') || 8790), today: arg('date') });
    break;
  }
  default:
    console.log(fs.readFileSync(fileURLToPath(import.meta.url), 'utf8').split('\n').slice(1, 15).map((l) => l.replace(/^\/\/ ?/, '')).join('\n'));
}
