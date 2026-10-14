#!/usr/bin/env python3
"""The theorem library as tools: search, statements, dependencies, checking, certificates.

Everything here reads mcp/index.json (built by build_index.py from the Lean environment)
or calls the Lean kernel; nothing is asserted on the server's own authority. Every answer
carries a trust label:

  kernel-checked  Lean accepted it and it uses only propext, Classical.choice, Quot.sound
  sorry           it depends on an unfinished proof (sorryAx)
  extra-axioms    it depends on another axiom (e.g. Lean.ofReduceBool from native_decide)
  evidence        a Python computation only, not a proof (e.g. the Brent pre-check)
  error           Lean rejected it

`td_server.py` serves these functions over MCP; `python3 tdlib.py picture` writes the
dependency picture PICTURE.md.
"""
from __future__ import annotations

import itertools
import json
import os
import re
import secrets
import subprocess
import tempfile
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN_DIR = ROOT / "lean"
INDEX = HERE / "index.json"
LADDERS = HERE / "ladders.json"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# ── Index ─────────────────────────────────────────────────────────────────────────

_cache: dict = {}


def index() -> dict:
    """The index, reloaded whenever index.json changes on disk."""
    mtime = INDEX.stat().st_mtime
    if _cache.get("mtime") != mtime:
        data = json.loads(INDEX.read_text())
        _cache.update(mtime=mtime, data=data, by_name={d["name"]: d for d in data["decls"]})
    return _cache["data"]


def by_name() -> dict[str, dict]:
    index()
    return _cache["by_name"]


def resolve(name: str) -> list[str]:
    """Exact name, else every declaration whose name ends with `.name`."""
    names = by_name()
    if name in names:
        return [name]
    return sorted(n for n in names if n.endswith("." + name))


def _one(name: str) -> dict:
    hits = resolve(name)
    if not hits:
        raise ValueError(f"no declaration named {name!r}; try search")
    if len(hits) > 1:
        raise ValueError(f"{name!r} is ambiguous: {hits}")
    return by_name()[hits[0]]


def _summary(d: dict) -> dict:
    return {k: d[k] for k in ("name", "kind", "type", "trust", "file", "line")} | {
        "doc": d["doc"].strip().split("\n\n")[0]}


def search(query: str, kind: str | None = None, limit: int = 10) -> list[dict]:
    """Rank declarations by query words found in the name (×3), docstring (×2), type (×1)."""
    words = [w for w in re.split(r"\W+", query.lower()) if w]
    scored = []
    for d in index()["decls"]:
        if kind and d["kind"] != kind:
            continue
        name, doc, ty = d["name"].lower(), d["doc"].lower(), d["type"].lower()
        score = sum(3 * (w in name) + 2 * (w in doc) + (w in ty) for w in words)
        if query.lower() in name:
            score += 5
        if score:
            scored.append((score, d["kind"] == "theorem", d["name"]))
    scored.sort(key=lambda s: (-s[0], not s[1], s[2]))
    return [_summary(by_name()[n]) for _, _, n in scored[:limit]]


def statement(name: str, with_source: bool = True) -> dict:
    """Full record of one declaration, optionally with its Lean source."""
    d = dict(_one(name))
    if with_source and d["line"]:
        lines = (ROOT / d["file"]).read_text().splitlines()
        lo = d["line"] - 1
        while lo > 0 and lines[lo - 1].strip() and not lines[lo - 1].startswith(("theorem", "def")):
            lo -= 1                                     # pull in the docstring above
        d["source"] = "\n".join(lines[lo:min(d["end_line"], lo + 120)])
    return d


def depends(name: str, direction: str = "uses", depth: int = 1) -> dict:
    """Declarations `name` uses (or that use it, direction='used_by'), up to `depth` hops."""
    if direction not in ("uses", "used_by"):
        raise ValueError("direction must be 'uses' or 'used_by'")
    root = _one(name)["name"]
    seen, layers, q = {root}, [], [root]
    for _ in range(depth):
        nxt = sorted({m for n in q for m in by_name()[n][direction]} - seen)
        if not nxt:
            break
        seen.update(nxt)
        layers.append([_summary(by_name()[n]) | {"doc": ""} for n in nxt])
        q = nxt
    return {"root": root, "direction": direction, "layers": layers}


# ── Checking ──────────────────────────────────────────────────────────────────────

AXIOM_PROBE = """

open Lean in
run_meta do
  for (n, _) in (← getEnv).constants.map₂.toList do
    unless n.isInternal do
      let axs ← collectAxioms n
      IO.println s!"MARKER {(Json.mkObj [("name", toJson n.toString),
        ("axioms", toJson (axs.toList.map Name.toString))]).compress}"
"""

UNSAFE = re.compile(r"#eval|run_cmd|run_meta|run_elab|\bIO\.|unsafe|@\[extern|@\[implemented_by")


def trust(axioms: list[str]) -> str:
    if "sorryAx" in axioms:
        return "sorry"
    return "kernel-checked" if set(axioms) <= STANDARD else "extra-axioms"


def check(code: str, timeout: int = 900, allow_eval: bool = False) -> dict:
    """Compile Lean code against the library and report what the kernel accepted.

    Without `import` lines, every indexed module is imported. Each declaration the code adds
    is reported with its axioms and trust label. `#eval`/`run_*`/`IO.` are refused unless
    allow_eval, since they run arbitrary programs on this machine.
    """
    if not allow_eval and UNSAFE.search(code):
        return {"status": "refused", "trust": "error",
                "messages": "code uses #eval/run_*/IO/unsafe; pass allow_eval=true to run it"}
    if not re.search(r"^\s*import\s", code, re.M):
        code = "".join(f"import {m}\n" for m in index()["modules"]) + "\n" + code
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Candidate.lean"
        marker = "TDAXIOMS-" + secrets.token_hex(8)    # unforgeable by the submitted code
        src.write_text(code + AXIOM_PROBE.replace("MARKER", marker))
        try:
            r = subprocess.run(["lake", "env", "lean", str(src)], cwd=LEAN_DIR,
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"status": "timeout", "trust": "error",
                    "messages": f"no answer from Lean within {timeout}s"}
    decls, msgs = [], []
    for line in (r.stdout + r.stderr).splitlines():
        if line.startswith(marker + " "):
            d = json.loads(line[len(marker) + 1:])
            decls.append(d | {"trust": trust(d["axioms"])})
        else:
            msgs.append(line.replace(str(src), "<input>"))
    errors = r.returncode != 0 or any(": error" in m for m in msgs)
    if errors:
        overall = "error"
    elif any(d["trust"] == "sorry" for d in decls):
        overall = "sorry"
    elif any(d["trust"] == "extra-axioms" for d in decls):
        overall = "extra-axioms"
    else:
        overall = "kernel-checked"
    return {"status": "error" if errors else "ok", "trust": overall,
            "declarations": decls, "messages": "\n".join(msgs).strip()}


# ── Domain certificate: bilinear matrix multiplication schemes ───────────────────


def _shape(T, a: int, b: int, c: int, what: str) -> None:
    ok = (len(T) == a and all(len(M) == b for M in T) and
          all(len(row) == c for M in T for row in M) and
          all(isinstance(x, int) for M in T for row in M for x in row))
    if not ok:
        raise ValueError(f"{what} must be an integer array of shape [{a}][{b}][{c}]")


def _table(T) -> str:
    vec = lambda xs: "![" + ", ".join(xs) + "]"   # noqa: E731
    return vec([vec([vec([str(x) for x in row]) for row in M]) for M in T])


def check_bilinear(n: int, m: int, p: int, U: list, V: list, W: list,
                   lean: bool = True, timeout: int = 900) -> dict:
    """Check a rank-r scheme for n×m times m×p: U[t][i][j], V[t][j][l], W[t][a][b] over ℤ.

    First the Brent equations in Python (fast, `evidence`); if they hold and lean=true, a
    Lean certificate is generated and checked by `decide +kernel` (`kernel-checked`): it
    proves the scheme computes A·B over every ring.
    """
    r = len(U)
    _shape(U, r, n, m, "U"); _shape(V, r, m, p, "V"); _shape(W, r, n, p, "W")
    bad = []
    for i, j, k, l, a, b in itertools.product(range(n), range(m), range(m),
                                              range(p), range(n), range(p)):
        s = sum(U[t][i][j] * V[t][k][l] * W[t][a][b] for t in range(r))
        d = int(j == k and i == a and l == b)
        if s != d:
            bad.append({"i": i, "j": j, "k": k, "l": l, "a": a, "b": b, "sum": s, "want": d})
    out = {"shape": [n, m, p], "rank": r, "brent_failures": len(bad), "first_failures": bad[:5]}
    if bad or not lean:
        return out | {"trust": "error" if bad else "evidence"}
    cert = f"""import TDLean.Inference.Bilinear

namespace TDLean.Inference.Bilinear

/-- Candidate ⟨{n},{m},{p}⟩ scheme of rank {r}, submitted through the MCP server. -/
def cand : Bilinear {n} {m} {p} {r} where
  U := {_table(U)}
  V := {_table(V)}
  W := {_table(W)}

set_option maxRecDepth 100000 in
theorem cand_brent : cand.Brent := brentB_sound _ (by decide +kernel)

theorem cand_correct {{R : Type*}} [Ring R]
    (A : Matrix (Fin {n}) (Fin {m}) R) (B : Matrix (Fin {m}) (Fin {p}) R) :
    cand.apply A B = A * B :=
  apply_eq_mul cand cand_brent A B

end TDLean.Inference.Bilinear
"""
    res = check(cert, timeout=timeout)
    return out | {"trust": res["trust"], "lean": res, "certificate": cert}


# ── The picture: ladders as dependency graphs ────────────────────────────────────


def _reach() -> dict[str, set[str]]:
    """Transitive `uses` closure of every declaration (memoised)."""
    if "reach" in _cache and _cache.get("reach_mtime") == _cache.get("mtime"):
        return _cache["reach"]
    names = by_name()
    reach: dict[str, set[str]] = {}

    def go(n: str) -> set[str]:
        if n not in reach:
            reach[n] = set()
            acc: set[str] = set()
            for u in names[n]["uses"]:
                acc |= {u} | go(u)
            reach[n] = acc
        return reach[n]

    for n in names:
        go(n)
    _cache.update(reach=reach, reach_mtime=_cache["mtime"])
    return reach


def ladder(key: str = "omega") -> dict:
    """A curated ladder (ladders.json) as a graph: edge a → b when b depends on a with no
    other rung in between. Open rungs (not yet formalized) hang off their prerequisites."""
    spec = json.loads(LADDERS.read_text())
    if key not in spec:
        raise ValueError(f"unknown ladder {key!r}; have {sorted(spec)}")
    L = spec[key]
    names, reach = by_name(), _reach()
    rungs = [n for n in L["nodes"] if n in names]
    missing = [n for n in L["nodes"] if n not in names]
    edges = []
    for b in rungs:
        below = [a for a in rungs if a != b and a in reach[b]]
        for a in below:
            if not any(c != a and c in reach[b] and a in reach[c] for c in below):
                edges.append((a, b))
    open_edges = [(pre, o) for o, pres in L.get("open", {}).items() for pre in pres]
    opens = list(L.get("open", {}))
    ids = {n: f"n{i}" for i, n in enumerate(rungs + opens)}
    short = lambda n: n.removeprefix("TDLean.")   # noqa: E731
    lines = ["flowchart BT"]
    for n in rungs:
        lab = f"{short(n)}<br/><i>{L['nodes'][n]}</i>".replace('"', "'")
        lines.append(f'  {ids[n]}["{lab}"]:::{names[n]["trust"].replace("-", "_")}')
    for o in opens:
        lines.append(f'  {ids[o]}["{o}"]:::open')
    lines += [f"  {ids[a]} --> {ids[b]}" for a, b in edges]
    lines += [f"  {ids[a]} -.-> {ids[b]}" for a, b in open_edges if a in ids]
    lines += ["  classDef kernel_checked fill:#d4f7d4,stroke:#2a7a2a",
              "  classDef sorry fill:#f7d4d4,stroke:#a33",
              "  classDef extra_axioms fill:#f7ecd4,stroke:#a73",
              "  classDef open fill:#eee,stroke:#999,stroke-dasharray: 4 3"]
    return {"title": L["title"], "rungs": [{"name": n, "label": L["nodes"][n],
                                            "trust": names[n]["trust"]} for n in rungs],
            "open": opens, "edges": edges, "missing": missing, "mermaid": "\n".join(lines)}


def picture() -> str:
    """Markdown with every ladder's graph, regenerated from the index."""
    data = index()
    counts: dict[str, int] = {}
    for d in data["decls"]:
        counts[d["trust"]] = counts.get(d["trust"], 0) + 1
    out = ["# The picture: what is proved, and what it rests on", "",
           "Generated by `python3 mcp/tdlib.py picture` from `mcp/index.json`, which is read",
           "out of the Lean environment (types, axioms and dependencies as the kernel sees",
           "them). Edges run from a result to the results that use it, transitively reduced",
           "to the curated rungs in `mcp/ladders.json`. Green: kernel-checked with only",
           "propext, Classical.choice and Quot.sound. Grey dashed: not formalized yet.", "",
           f"Library: {len(data['decls'])} declarations in {len(data['modules'])} modules; "
           + ", ".join(f"{v} {k}" for k, v in sorted(counts.items())) + ".", ""]
    for key in json.loads(LADDERS.read_text()):
        g = ladder(key)
        out += [f"## {g['title']}", "", "```mermaid", g["mermaid"], "```", ""]
        if g["missing"]:
            out += [f"Missing from the index (renamed?): {', '.join(g['missing'])}", ""]
    return "\n".join(out)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["picture"]:
        (HERE / "PICTURE.md").write_text(picture())
        print("wrote mcp/PICTURE.md")
    else:
        sys.exit("usage: tdlib.py picture")
