#!/usr/bin/env python3
"""One-page status of the library: build, banned terms, Mathlib-free core, classical guards.

    scripts/status_report.py [BUILD_LOG] [--tsv HISTORY]

Run from `lean/` (or anywhere: it changes to `lean/`). Prints a Markdown report to stdout:

- the build result read from BUILD_LOG, if given (EXIT line, job count, failed modules);
- `check_sorry.sh` (banned terms);
- `check_core.py` per-area counts of Mathlib-free core modules;
- axiom guards (`#guard_msgs` + `#print axioms`) across TDLean, by area: how many there are and
  how many still list `Classical.choice`, `Quot.sound`, `propext`, or nothing.

With --tsv HISTORY, also appends one line (date, exit, core clean/total, guards, choice guards)
so progress can be tracked over time. Used by scripts/nightly.sh.
"""
import collections, datetime, os, pathlib, re, subprocess, sys

LEAN = pathlib.Path(__file__).resolve().parent.parent
os.chdir(LEAN)

args = [a for a in sys.argv[1:]]
hist = None
if "--tsv" in args:
    i = args.index("--tsv")
    hist = args[i + 1]
    del args[i:i + 2]
log = args[0] if args else None

out = [f"# TDLean status, {datetime.datetime.now(datetime.timezone.utc):%Y-%m-%d %H:%M} UTC", ""]
head = subprocess.run(["git", "log", "--oneline", "-1"], capture_output=True, text=True).stdout.strip()
out.append(f"Commit: `{head}`")
out.append("")

# Build
exit_code = "n/a"
if log and os.path.exists(log):
    t = open(log, encoding="utf-8", errors="replace").read()
    m = re.findall(r"^EXIT (\d+)", t, re.M)
    exit_code = m[-1] if m else "none (killed?)"
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", t)
    failed = re.findall(r"^✖ \[\d+/\d+\] Building (\S+)", t, re.M)
    guard_only = set()
    for f in failed:
        path = f.replace(".", "/") + ".lean"
        errs = re.findall(rf"^error: {re.escape(path)}:\d+:\d+: (.*)$", t, re.M)
        if errs and all("guard_msgs" in e for e in errs):
            guard_only.add(f)
    out += ["## Build", "", f"- EXIT: {exit_code}" + (f" ({jobs[-1]} jobs)" if jobs else ""),
            f"- failed modules: {len(failed)} ({len(guard_only)} only on guard text; "
            f"fix with `scripts/guards_from_log.py`)"]
    for f in failed[:30]:
        out.append(f"  - `{f}`" + (" (guard)" if f in guard_only else ""))
    if len(failed) > 30:
        out.append(f"  - … {len(failed) - 30} more")
    out.append("")

# Banned terms
s = subprocess.run(["bash", "scripts/check_sorry.sh"], capture_output=True, text=True)
out += ["## Banned terms (check_sorry.sh)", "", "```", (s.stdout + s.stderr).strip()[-600:], "```", ""]

# Mathlib-free core
c = subprocess.run([sys.executable, "scripts/check_core.py"], capture_output=True, text=True).stdout
table = c.split("\n\n")[0]
tot = re.search(r"^TOTAL\s+(\d+)\s+(\d+)", c, re.M)
out += ["## Mathlib-free core (check_core.py)", "", "```", table.strip(), "```", ""]

# Guards
GUARD = re.compile(r"/--\s*info:(.*?)-/\s*(?:set_option[^\n]*\n\s*)?#guard_msgs[^\n]*\n\s*#print axioms\s+(\S+)", re.S)
per = collections.defaultdict(collections.Counter)
for p in pathlib.Path("TDLean").rglob("*.lean"):
    txt = p.read_text(encoding="utf-8", errors="replace")
    if "#print axioms" not in txt:
        continue
    for m in GUARD.finditer(txt):
        # counted under the area of the guarded declaration (TDLean.<Area>.…)
        nm = m.group(2).split(".")
        area = nm[1] if len(nm) > 2 and nm[0] == "TDLean" else "(other)"
        msg = " ".join(m.group(1).split())
        k = per[area]
        k["guards"] += 1
        if "Classical.choice" in msg:
            k["choice"] += 1
        elif "Quot.sound" in msg:
            k["quot"] += 1
        elif "propext" in msg:
            k["propext"] += 1
        elif "does not depend on any axioms" in msg:
            k["none"] += 1
allk = collections.Counter()
for k in per.values():
    allk.update(k)
out += ["## Axiom guards", "",
        "| area of the guarded result | guards | choice | Quot.sound (no choice) | propext only | none |",
        "|---|---|---|---|---|---|"]
for a in sorted(per, key=lambda a: -per[a]["guards"]):
    k = per[a]
    out.append(f"| {a} | {k['guards']} | {k['choice']} | {k['quot']} | {k['propext']} | {k['none']} |")
out.append(f"| **total** | {allk['guards']} | {allk['choice']} | {allk['quot']} | {allk['propext']} | {allk['none']} |")
out.append("")
print("\n".join(out))

if hist:
    newfile = not os.path.exists(hist)
    with open(hist, "a") as h:
        if newfile:
            h.write("date\tcommit\texit\tcore_clean\tcore_total\tguards\tchoice_guards\n")
        h.write("\t".join([
            f"{datetime.datetime.now(datetime.timezone.utc):%Y-%m-%d}", head.split()[0] if head else "",
            str(exit_code), tot.group(2) if tot else "", tot.group(1) if tot else "",
            str(allk["guards"]), str(allk["choice"])]) + "\n")
