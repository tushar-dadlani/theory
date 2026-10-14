#!/usr/bin/env python3
"""Inventory of the Coq/Rocq development, per top-level directory: the migration baseline.

Counts, from tracked *.v files with comments stripped (a line-based scan, not a Coq parse):
  results      Theorem/Lemma/Corollary/Proposition/Fact/Remark/Example
  admitted     `Admitted.` -- proofs left unfinished
  axioms       global `Axiom`/`Parameter`/`Conjecture` (and the plural forms): assumptions
               every downstream result inherits
  section_hyp  `Hypothesis`/`Variable` inside sections: these become ordinary arguments,
               so they are NOT assumptions of the development

Usage:  coq_inventory.py [--json]       (writes a Markdown table to stdout)
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COMMENT = re.compile(r"\(\*.*?\*\)", re.S)
PATTERNS = {
    "results": re.compile(r"^\s*(?:Local\s+|Global\s+)?(Theorem|Lemma|Corollary|Proposition|Fact|"
                          r"Remark|Example)\s", re.M),
    "admitted": re.compile(r"\bAdmitted\s*\.", re.M),
    "axioms": re.compile(r"^\s*(?:Local\s+|Global\s+)?(Axiom|Axioms|Parameter|Parameters|"
                         r"Conjecture)\s", re.M),
    "section_hyp": re.compile(r"^\s*(Hypothesis|Hypotheses|Variable|Variables)\s", re.M),
}


def strip_comments(src: str) -> str:
    # Coq comments nest; strip innermost first until none remain.
    prev = None
    while prev != src:
        prev, src = src, COMMENT.sub(" ", src)
    return src


def inventory() -> dict[str, dict[str, int]]:
    files = subprocess.run(["git", "ls-files", "*.v"], cwd=ROOT, capture_output=True,
                           text=True, check=True).stdout.split()
    rows: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    for f in files:
        src = (ROOT / f).read_text(errors="replace")
        top = f.split("/")[0] if "/" in f else "."
        row = rows[top]
        row["files"] += 1
        row["lines"] += src.count("\n")
        body = strip_comments(src)
        for k, pat in PATTERNS.items():
            row[k] += len(pat.findall(body))
    return {k: dict(v) for k, v in sorted(rows.items(), key=lambda kv: -kv[1]["lines"])}


def main() -> None:
    inv = inventory()
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(inv, indent=1))
        return
    cols = ["files", "lines", "results", "admitted", "axioms", "section_hyp"]
    print("| directory | " + " | ".join(cols) + " |")
    print("|---|" + "---:|" * len(cols))
    tot = defaultdict(int)
    for d, row in inv.items():
        print(f"| `{d}` | " + " | ".join(f"{row.get(c, 0):,}" for c in cols) + " |")
        for c in cols:
            tot[c] += row.get(c, 0)
    print("| **total** | " + " | ".join(f"**{tot[c]:,}**" for c in cols) + " |")


if __name__ == "__main__":
    main()
