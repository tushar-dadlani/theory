"""Pipeline sanity checks. Run before trusting analyze.py output."""

from __future__ import annotations

import csv
import json
import sys
import urllib.request
from pathlib import Path

import numpy as np

from spectral import KD_MILLI, contact_map, parse_cif

HERE = Path(__file__).parent
DATA = HERE / "data"
UA = {"User-Agent": "td-theory-plddt-spectral/0.1"}


def main() -> int:
    with (DATA / "manifest.csv").open() as f:
        rows = list(csv.DictReader(f))
    print(f"manifest: {len(rows)} structures\n")

    fails = []

    # --- 1. pLDDT from CIF B-factor matches the AFDB confidence JSON ---
    print("[1] pLDDT: CIF B-factor vs plddtDocUrl JSON (5 accessions)")
    for row in rows[:5]:
        p = parse_cif(HERE / row["cif"], row["accession"])
        if p is None:
            fails.append(f"parse failed: {row['accession']}")
            continue
        req = urllib.request.Request(row["plddt_doc_url"], headers=UA)
        with urllib.request.urlopen(req, timeout=60) as r:
            doc = json.loads(r.read())
        ref = np.array(doc["confidenceScore"], dtype=float)
        # parse_cif drops non-standard residues; compare on the common prefix length
        n = min(len(ref), p.n)
        delta = np.abs(ref[:n] - p.plddt[:n]).max()
        ok = delta < 0.01 and abs(len(ref) - p.n) <= 2
        print(f"    {row['accession']:<10} n_cif={p.n:<4} n_json={len(ref):<4} "
              f"max|delta|={delta:.4f}  {'OK' if ok else 'MISMATCH'}")
        if not ok:
            fails.append(f"plddt mismatch: {row['accession']} delta={delta}")

    # --- 2. contact map shape ---
    print("\n[2] contact map: symmetry, zero diagonal, plausible coordination")
    # Sample across the whole manifest: it is ordered by stratum, so rows[:40] would be
    # all-disordered and show an artificially low coordination number.
    coords = []
    for row in rows[::12]:
        p = parse_cif(HERE / row["cif"], row["accession"])
        if p is None:
            continue
        cm = contact_map(p)
        if not np.array_equal(cm, cm.T):
            fails.append(f"asymmetric contact map: {row['accession']}")
        if cm.diagonal().any():
            fails.append(f"nonzero diagonal: {row['accession']}")
        coords.append(np.median(cm.sum(axis=1)))
    med = float(np.median(coords))
    print(f"    median coordination across {len(coords)} proteins: {med:.1f}")
    print(f"    {'OK' if 4 <= med <= 14 else 'IMPLAUSIBLE'} (expect ~6-10 at 8A CB-CB)")
    if not (4 <= med <= 14):
        fails.append(f"implausible coordination: {med}")

    # --- 3. KD table completeness ---
    print("\n[3] KD table")
    print(f"    {len(KD_MILLI)} residues, range [{min(KD_MILLI.values())}, "
          f"{max(KD_MILLI.values())}]")
    if len(KD_MILLI) != 20:
        fails.append(f"KD table has {len(KD_MILLI)} entries, expected 20")

    # --- 4. pLDDT spread (the stratified test needs disordered proteins to exist) ---
    print("\n[4] sample spread")
    mp = np.array([float(r["mean_plddt"]) for r in rows])
    print(f"    mean pLDDT: min={mp.min():.1f} median={np.median(mp):.1f} max={mp.max():.1f}")
    print(f"    proteins with mean pLDDT < 70: {(mp < 70).sum()}")
    print(f"    proteins with mean pLDDT > 85: {(mp > 85).sum()}")
    if (mp < 70).sum() < 50 or (mp > 85).sum() < 50:
        fails.append("sample lacks spread for the stratified test")

    # --- 5. disk ---
    print("\n[5] disk")
    total = sum(f.stat().st_size for f in DATA.rglob("*") if f.is_file())
    print(f"    data/ = {total / 1e6:.0f} MB  {'OK' if total < 500e6 else 'OVER BUDGET'}")
    if total >= 500e6:
        fails.append(f"disk over budget: {total / 1e6:.0f} MB")

    print("\n" + ("=" * 50))
    if fails:
        print(f"FAILED ({len(fails)}):")
        for x in fails:
            print(f"  - {x}")
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
