"""E4: check that the Coq `Spec` and the Python implementation agree.

The two are independent implementations of the same definition, so if they
disagree, at least one is wrong. Emits a Coq file carrying a real protein's
hydropathy profile, computes `Spec (tridiag h c) n` with vm_compute, and
compares residue by residue against spectral.py.

Uses window=0 (raw Kyte-Doolittle, no smoothing) so the diagonal matches the
Coq `h` exactly; smoothing is a Python-side preprocessing step with no Coq
counterpart.

Run from the experiment root:  .venv/bin/python crosscheck.py
"""

from __future__ import annotations

import csv
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

from spectral import KD_MILLI, gersh_radius, hydropathy, parse_cif

HERE = Path(__file__).parent
COQ = HERE / "coq"
COUPLING = 100


def coq_spec(h: list[int], n: int, c: int) -> list[str]:
    """Compute Spec (tridiag h c) n in Rocq, return the sign vector."""
    body = "; ".join(str(x) for x in h)
    src = f"""From ProteinSpectral Require Import Spectral.
From Stdlib Require Import ZArith.ZArith Lists.List.
Import ListNotations.
Open Scope Z_scope.
Definition hs : list Z := [{body}].
Definition h (i : nat) : Z := nth i hs 0.
Eval vm_compute in (Spec (tridiag h {c}) {n}).
"""
    with tempfile.NamedTemporaryFile(
        "w", suffix=".v", dir=COQ, delete=False
    ) as f:
        f.write(src)
        path = Path(f.name)
    try:
        r = subprocess.run(
            ["coqc", "-Q", ".", "ProteinSpectral", path.name],
            cwd=COQ, capture_output=True, text=True, timeout=600,
        )
        if r.returncode != 0:
            print(r.stdout + r.stderr, file=sys.stderr)
            raise SystemExit("coqc failed")
        return re.findall(r"\b(Ordered|Transition)\b", r.stdout)
    finally:
        for ext in ("", "o", "os", "ok"):
            path.with_suffix(".v" + ext).unlink(missing_ok=True)
        path.with_suffix(".glob").unlink(missing_ok=True)
        (COQ / f".{path.stem}.aux").unlink(missing_ok=True)


def main() -> int:
    with (HERE / "data" / "manifest.csv").open() as f:
        rows = list(csv.DictReader(f))
    # shortest protein keeps the Coq term small
    rows.sort(key=lambda r: int(r["length"]))
    row = rows[0]
    p = parse_cif(HERE / row["cif"], row["accession"])
    if p is None:
        raise SystemExit("parse failed")

    h = [int(x) for x in hydropathy(p, window=0)]
    n = p.n
    print(f"protein {p.accession}, n = {n}, coupling = {COUPLING}")

    # Python side, same definition: stability = h - c * degree
    py_stab = hydropathy(p, window=0) - gersh_radius(p, "tridiag", COUPLING)
    py = ["Ordered" if s > 0 else "Transition" for s in py_stab]

    print("running rocq...")
    cq = coq_spec(h, n, COUPLING)

    if len(cq) != n:
        print(f"FAIL: coq returned {len(cq)} signs, expected {n}")
        return 1

    mismatches = [(i, a, b) for i, (a, b) in enumerate(zip(py, cq)) if a != b]
    n_ord = sum(1 for x in cq if x == "Ordered")
    print(f"coq:    {n_ord} Ordered, {n - n_ord} Transition")
    print(f"python: {py.count('Ordered')} Ordered, {py.count('Transition')} Transition")

    if mismatches:
        print(f"FAIL: {len(mismatches)} mismatches, first 5: {mismatches[:5]}")
        return 1
    print(f"PASS: all {n} residues agree")

    # The interior residues must also satisfy the Coq theorem
    # tridiag_stability_interior: stability i = h i - 2|c|
    interior = np.arange(1, n - 1)
    expected = np.array(h)[interior] - 2 * abs(COUPLING)
    if not np.array_equal(py_stab[interior], expected):
        print("FAIL: interior stability disagrees with tridiag_stability_interior")
        return 1
    print(f"PASS: {len(interior)} interior residues match tridiag_stability_interior")
    return 0


if __name__ == "__main__":
    sys.exit(main())
