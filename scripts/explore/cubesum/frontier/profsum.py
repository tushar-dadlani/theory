"""Summarise a `set_option profiler true` build log of a generated certificate by declaration kind.

    python3 -I profsum.py LOG LEANFILE

Each "<file>:<line>:0: type checking took Xs" line is attributed to the declaration starting at that line
of LEANFILE (theorem/def name prefix: htb* table chunks, tUD/tLD streamed tables, lw* head checkpoints, V*
scale checks, ...). Prints seconds per name prefix plus the unattributed profiler lines.
"""
import re
import sys
from collections import defaultdict

log, src = sys.argv[1], sys.argv[2]
lines = open(src).read().split("\n")
tot = defaultdict(float)
cnt = defaultdict(int)
other = defaultdict(float)
for ln in open(log):
    m = re.search(r":(\d+):\d+: (\w[\w ]*?) took ([\d.]+)(m?s)", ln)
    if m:
        i = int(m.group(1)) - 1
        t = float(m.group(3)) / (1000 if m.group(4) == "ms" else 1)
        name = "?"
        for j in range(i, min(i + 4, len(lines))):
            mm = re.match(r"(?:theorem|def|abbrev) (\S+)", lines[j])
            if mm:
                name = mm.group(1)
                break
        key = re.sub(r"_\d+$", "_*", re.sub(r"\d{2,}", "<p>", name, count=1))
        tot[(m.group(2), key)] += t
        cnt[(m.group(2), key)] += 1
        continue
    m = re.search(r"^(\w[\w .]*?) took ([\d.]+)(m?s)", ln.strip())
    if m:
        other[m.group(1)] += float(m.group(2)) / (1000 if m.group(3) == "ms" else 1)
for (kind, key), t in sorted(tot.items(), key=lambda kv: -kv[1]):
    print(f"{t:8.1f} s  {kind:14s} {key} (x{cnt[(kind, key)]})")
for k, t in other.items():
    print(f"{t:8.1f} s  {k} (no position)")
print(f"{sum(tot.values()) + sum(other.values()):8.1f} s  total over profiler lines (threshold 1 s)")
