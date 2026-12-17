#!/usr/bin/env python3
"""Rewrite `#guard_msgs` axiom guards from a failed `lake build` log, without re-running Lean.

    scripts/guards_from_log.py LOG LEAN_DIR [--apply]

Reads the "Docstring on `#guard_msgs` does not match" errors in LOG, takes the generated message
Lean printed, and (with --apply) writes it into the guard's docstring. A guard is only rewritten
when the new axiom set is a subset of the old one: guards may lose axioms, never gain them; any
other mismatch is listed as REFUSED and left alone. Without --apply it is a dry run.
Cheaper than refresh_guards.py (which re-probes with Lean) when a full build log already exists.
"""
import re, sys, os

log, root = sys.argv[1], sys.argv[2]
apply = "--apply" in sys.argv
lines = open(log, encoding="utf-8", errors="replace").read().split("\n")

AX = re.compile(r"'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

def axset(msg):
    m = AX.search(msg)
    if not m:
        return None, None
    return m.group(1), frozenset(a.strip() for a in (m.group(2) or "").split(",") if a.strip())

fixes = []   # (file, line, newmsg, name, old, new)
bad = []
i = 0
err = re.compile(r"^error: (\S+\.lean):(\d+):\d+: ❌️ Docstring on `#guard_msgs` does not match")
while i < len(lines):
    m = err.match(lines[i])
    if not m:
        i += 1
        continue
    f, ln = m.group(1), int(m.group(2))
    i += 1
    while i < len(lines) and lines[i].strip() == "":
        i += 1
    old, new = [], []
    while i < len(lines) and (lines[i].startswith("- ") or lines[i].startswith("+ ") or lines[i].startswith("  ")):
        t = lines[i]
        if t.startswith("- "):
            old.append(t[2:])
        elif t.startswith("+ "):
            new.append(t[2:])
        else:
            old.append(t[2:]); new.append(t[2:])
        i += 1
    om, nm = " ".join(old), " ".join(new)
    n1, a_old = axset(om)
    n2, a_new = axset(nm)
    if n1 is None or n2 is None or n1 != n2 or not a_new <= a_old:
        bad.append((f, ln, om, nm))
        continue
    fixes.append((f, ln, "\n".join(new), n1, a_old, a_new))

print(f"{len(fixes)} rewritable guards, {len(bad)} refused")
for b in bad:
    print("REFUSED", b)
lost = {}
for _, _, _, _, o, n in fixes:
    for a in o - n:
        lost[a] = lost.get(a, 0) + 1
print("axioms lost:", lost)

if apply:
    byfile = {}
    for f, ln, msg, *_ in fixes:
        byfile.setdefault(f, []).append((ln, msg))
    for f, items in byfile.items():
        p = os.path.join(root, f)
        src = open(p, encoding="utf-8").read().split("\n")
        for ln, msg in sorted(items, reverse=True):
            s = ln - 1
            if src[s].lstrip().startswith("#guard_msgs"):
                e = s - 1
                assert src[e].rstrip().endswith("-/"), (p, ln, src[e])
                s = e
                while not src[s].lstrip().startswith("/--"):
                    s -= 1
            else:
                assert src[s].lstrip().startswith("/--"), (p, ln, src[s])
                e = s
                while "-/" not in src[e]:
                    e += 1
            src[s:e + 1] = ["/-- " + msg + " -/"]
        open(p, "w", encoding="utf-8").write("\n".join(src))
    print("applied to", len(byfile), "files")
