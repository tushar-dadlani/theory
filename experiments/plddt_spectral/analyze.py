"""E1/E2/E3: does Gershgorin stability predict pLDDT beyond hydrophobicity?

Predictions are pre-registered in out/prereg.md (written before this file existed).

E1  per-protein Spearman rho, reported as a distribution across proteins
E2  sign test: is rho_contact < rho_tridiag? (paired Wilcoxon)
E3  stratified: recompute inside contiguous pLDDT > 70 stretches only

Residues are never pooled across proteins: that would inflate n to ~150k and let
between-protein differences masquerade as within-protein signal.
"""

from __future__ import annotations

import csv
import json
import sys
from pathlib import Path

import numpy as np
from scipy import stats

from spectral import (
    DEFAULT_COUPLING,
    KD_MILLI,
    Protein,
    contact_map,
    hydropathy,
    parse_cif,
    stability,
    terminus_distance,
)

HERE = Path(__file__).parent
DATA = HERE / "data"
OUT = HERE / "out"

PLDDT_ORDERED = 70.0     # AFDB's "confident" threshold
MIN_RUN = 30             # a domain must be this long to count
MIN_RESIDUES = 30        # need this many residues to compute a correlation
COUPLING_GRID = [0, 25, 50, 100, 200, 500, 1000, 2000, 5000]


def load_proteins() -> list[Protein]:
    with (DATA / "manifest.csv").open() as f:
        rows = list(csv.DictReader(f))
    out = []
    for i, row in enumerate(rows):
        p = parse_cif(HERE / row["cif"], row["accession"])
        if p is not None and p.n >= MIN_RESIDUES:
            out.append(p)
        if (i + 1) % 100 == 0:
            print(f"  parsed {i + 1}/{len(rows)}", file=sys.stderr)
    return out


def ordered_mask(plddt: np.ndarray) -> np.ndarray:
    """Residues inside a contiguous pLDDT > 70 run of length >= MIN_RUN."""
    conf = plddt > PLDDT_ORDERED
    mask = np.zeros_like(conf)
    start = None
    for i, c in enumerate(conf):
        if c and start is None:
            start = i
        elif not c and start is not None:
            if i - start >= MIN_RUN:
                mask[start:i] = True
            start = None
    if start is not None and len(conf) - start >= MIN_RUN:
        mask[start:] = True
    return mask


def rho(x: np.ndarray, y: np.ndarray) -> float:
    """Spearman, NaN if degenerate (constant input or too few points)."""
    if len(x) < MIN_RESIDUES or np.std(x) == 0 or np.std(y) == 0:
        return float("nan")
    r = stats.spearmanr(x, y).statistic
    return float(r) if np.isfinite(r) else float("nan")


def predictors(p: Protein, coupling: float = DEFAULT_COUPLING) -> dict[str, np.ndarray]:
    return {
        "kd_baseline": hydropathy(p),
        "tridiag": stability(p, "tridiag", coupling),
        "contact": stability(p, "contact", coupling),
        # E2 repair: the same model with the coupling term's sign flipped.
        "contact_flip": stability(p, "contact", coupling, sign=+1),
        "terminus": terminus_distance(p),
        "coordination": contact_map(p).sum(axis=1).astype(float),
    }


def summarize(values: list[float]) -> dict:
    v = np.array([x for x in values if np.isfinite(x)])
    if len(v) == 0:
        return {"n": 0, "median": float("nan"), "q1": float("nan"),
                "q3": float("nan"), "frac_pos": float("nan")}
    return {
        "n": int(len(v)),
        "median": float(np.median(v)),
        "q1": float(np.percentile(v, 25)),
        "q3": float(np.percentile(v, 75)),
        "frac_pos": float((v > 0).mean()),
    }


def main() -> int:
    OUT.mkdir(exist_ok=True)
    print("loading structures", file=sys.stderr)
    proteins = load_proteins()
    print(f"  {len(proteins)} proteins parsed", file=sys.stderr)

    names = ["kd_baseline", "tridiag", "contact", "contact_flip",
             "terminus", "coordination"]
    all_rho: dict[str, list[float]] = {k: [] for k in names}
    strat_rho: dict[str, list[float]] = {k: [] for k in names}
    per_protein = []

    for p in proteins:
        preds = predictors(p)
        mask = ordered_mask(p.plddt)
        row = {"accession": p.accession, "n": p.n,
               "mean_plddt": float(p.plddt.mean()),
               "n_ordered": int(mask.sum())}
        for k in names:
            r = rho(preds[k], p.plddt)
            all_rho[k].append(r)
            row[f"rho_{k}"] = r
            if mask.sum() >= MIN_RESIDUES:
                rs = rho(preds[k][mask], p.plddt[mask])
                strat_rho[k].append(rs)
                row[f"srho_{k}"] = rs
            else:
                row[f"srho_{k}"] = float("nan")
        per_protein.append(row)

    # E2: paired sign test, contact vs tridiag
    def paired(dct, a="contact", b="tridiag"):
        pairs = [(x, y) for x, y in zip(dct[a], dct[b])
                 if np.isfinite(x) and np.isfinite(y)]
        if len(pairs) < 10:
            return None
        xa = np.array([x for x, _ in pairs])
        xb = np.array([y for _, y in pairs])
        w = stats.wilcoxon(xa, xb)
        return {
            "n_pairs": len(pairs),
            "median_diff": float(np.median(xa - xb)),
            "frac_contact_worse": float((xa < xb).mean()),
            "wilcoxon_p": float(w.pvalue),
        }

    # coupling sweep, both signs. c=0 is pure hydropathy for either sign.
    sweep = []
    for c in COUPLING_GRID:
        neg = summarize([rho(stability(p, "contact", c, -1), p.plddt) for p in proteins])
        pos = summarize([rho(stability(p, "contact", c, +1), p.plddt) for p in proteins])
        sweep.append({"coupling": c, "minus": neg, "plus": pos})

    results = {
        "n_proteins": len(proteins),
        "n_stratified": len([r for r in per_protein
                             if np.isfinite(r.get("srho_tridiag", float("nan")))]),
        "unstratified": {k: summarize(all_rho[k]) for k in names},
        "stratified": {k: summarize(strat_rho[k]) for k in names},
        "e2_sign_test_unstratified": paired(all_rho),
        "e2_sign_test_stratified": paired(strat_rho),
        "p3_tridiag_vs_kd": {
            "median_abs_diff": float(np.nanmedian(np.abs(
                np.array(all_rho["tridiag"]) - np.array(all_rho["kd_baseline"])))),
            "n_identical_to_1e-9": int(np.sum(np.abs(
                np.array(all_rho["tridiag"]) - np.array(all_rho["kd_baseline"])) < 1e-9)),
        },
        "coupling_sweep_contact": sweep,
    }

    (OUT / "results.json").write_text(json.dumps(results, indent=2))
    with (OUT / "per_protein.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(per_protein[0].keys()))
        w.writeheader()
        w.writerows(per_protein)

    # console summary
    print("\n=== E1: per-protein Spearman vs pLDDT ===")
    print(f"{'predictor':<14} {'median':>8} {'IQR':>18} {'frac>0':>8}   (stratified)")
    for k in names:
        u, s = results["unstratified"][k], results["stratified"][k]
        print(f"{k:<14} {u['median']:>8.3f} "
              f"[{u['q1']:>6.3f},{u['q3']:>6.3f}] {u['frac_pos']:>8.2f}   "
              f"{s['median']:>7.3f} [{s['q1']:>6.3f},{s['q3']:>6.3f}] {s['frac_pos']:>5.2f}")

    print("\n=== E2: sign test (contact - tridiag) ===")
    for label, key in [("unstratified", "e2_sign_test_unstratified"),
                       ("stratified", "e2_sign_test_stratified")]:
        r = results[key]
        if r:
            print(f"  {label:<13} median diff {r['median_diff']:+.3f}, "
                  f"contact worse in {r['frac_contact_worse']:.0%} of proteins, "
                  f"wilcoxon p={r['wilcoxon_p']:.2e}")

    print("\n=== P3: tridiag vs KD baseline ===")
    p3 = results["p3_tridiag_vs_kd"]
    print(f"  median |rho_tridiag - rho_kd| = {p3['median_abs_diff']:.2e}")
    print(f"  identical to 1e-9 in {p3['n_identical_to_1e-9']}/{len(proteins)} proteins")

    print("\n=== coupling sweep (contact variant), both signs ===")
    print(f"  {'c':>5}  {'h - R (Coq)':>12}  {'h + R (flipped)':>16}")
    for s in sweep:
        print(f"  {s['coupling']:>5}  {s['minus']['median']:>+12.3f}  "
              f"{s['plus']['median']:>+16.3f}")

    print(f"\nwrote {OUT / 'results.json'} and {OUT / 'per_protein.csv'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
