#!/usr/bin/env python3
"""Build mcp/index.json: every TDLean declaration in the given modules, as the Lean kernel sees it.

Runs ExportIndex.lean.body (prefixed with the imports) through `lake env lean`, then adds
reverse edges (`used_by`) and a trust label per declaration:

  kernel-checked  axioms ⊆ {propext, Classical.choice, Quot.sound}
  sorry           depends on sorryAx (an unfinished proof somewhere below it)
  extra-axioms    depends on any other axiom (listed in `axioms`)

Hypotheses written into a statement (e.g. a `RoundModel` argument) are visible in its
type and are not separately labelled.

Usage:  build_index.py [MODULE_GLOB ...]     (default: the matmul harness modules)
"""
from __future__ import annotations

import glob
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent / "lean"
INDEX = HERE / "index.json"
DEFAULT_GLOBS = [f"TDLean/{d}/*.lean" for d in ("Inference", "Omega", "IO", "Float", "Fourier")]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def trust(axioms: list[str]) -> str:
    if "sorryAx" in axioms:
        return "sorry"
    return "kernel-checked" if set(axioms) <= STANDARD else "extra-axioms"


def modules(globs: list[str]) -> list[str]:
    files = sorted({f for g in globs for f in glob.glob(g, root_dir=LEAN_DIR)})
    return [f.removesuffix(".lean").replace("/", ".") for f in files]


def export(mods: list[str]) -> list[dict]:
    body = (HERE / "ExportIndex.lean.body").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Export.lean"
        out = Path(tmp) / "decls.jsonl"
        src.write_text("".join(f"import {m}\n" for m in mods) + body)
        r = subprocess.run(["lake", "env", "lean", str(src)], cwd=LEAN_DIR,
                           env={**os.environ, "TD_INDEX_OUT": str(out)},
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit(f"export failed:\n{r.stdout}\n{r.stderr}")
        print(r.stdout.strip())
        return [json.loads(line) for line in out.read_text().splitlines()]


def main() -> None:
    mods = modules(sys.argv[1:] or DEFAULT_GLOBS)
    decls = export(mods)
    by_name = {d["name"]: d for d in decls}
    for d in decls:
        d["uses"] = sorted(u for u in d["uses"] if u in by_name)
        d["used_by"] = []
        d["trust"] = trust(d["axioms"])
        d["file"] = "lean/" + d["module"].replace(".", "/") + ".lean"
    for d in decls:
        for u in d["uses"]:
            by_name[u]["used_by"].append(d["name"])
    for d in decls:
        d["used_by"].sort()
    decls.sort(key=lambda d: (d["module"], d["line"]))
    INDEX.write_text(json.dumps({"modules": mods, "decls": decls}, ensure_ascii=False, indent=0))
    counts: dict[str, int] = {}
    for d in decls:
        counts[d["trust"]] = counts.get(d["trust"], 0) + 1
    print(f"wrote {INDEX.relative_to(HERE.parent)}: {len(decls)} declarations, "
          f"{len(mods)} modules, trust {counts}")


if __name__ == "__main__":
    main()
