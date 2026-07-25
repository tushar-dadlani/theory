# Pre-registration

**Written:** 2026-07-25T01:54:50Z
**Repo state:** `td-theory` @ `645e893`
**Status when written:** `fetch.py` running; `spectral.py` written; **`analyze.py` not yet written and never run.** No correlation between any predictor and pLDDT has been computed at this point.

---

## Hypotheses under test

The model in `biology/bio_spectral_axioms.v` / `biology/bio_dirac_proofs.v` scores each
residue by

```
stability_i = h_i - R_i          h_i = Kyte-Doolittle hydropathy
                                 R_i = Gershgorin radius = sum_{j != i} |D[i][j]|
```

and classifies `Ordered` when `stability_i > 0`. Two off-diagonal variants:

- **(a) `tridiag`** — `D[i][j] = c` for `|i-j| = 1`. This is `protein_D` exactly as written
  in Coq. `R_i = 2c` for interior residues.
- **(b) `contact`** — `D[i][j] = c` when CB-CB < 8A. `R_i = c * (coordination number)`.

Ground truth is per-residue AlphaFold pLDDT.

## Predictions, committed in advance

**P1 (the sign test — the main pre-registered claim).**
In variant (b), `R_i` is proportional to residue coordination number. A heavily contacted
residue is buried and well-packed, which empirically means **high** pLDDT. The model
*subtracts* `R_i`, so it assigns such residues **low** stability. The sign convention
therefore appears inverted relative to the physics.

> **Predicted: rho_b < rho_a.** Adding real contact information will make the model
> *worse*, not better.

Paired per-protein comparison, Wilcoxon signed-rank.

**P1a (direct corollary).** `corr(coordination_number_i, pLDDT_i) > 0` per protein. If this
holds, subtracting `R_i` is provably the wrong direction, independent of anything else in
the analysis.

**P2 (the stratification test).**
Disordered regions are both hydrophilic and low-pLDDT, so any hydropathy-derived score
correlates with pLDDT for reasons that predate this theory by forty years. Restricting to
residues inside contiguous pLDDT > 70 stretches (min length 30) removes that axis.

> **Predicted: rho drops sharply under stratification for all variants**, and the
> stratified rho for (a) is not distinguishable from the plain windowed-KD baseline.

**P3 (the null-model claim).**
Because `protein_D` is tridiagonal with a *constant* off-diagonal, `R_i = 2c` for every
interior residue, so `stability_i = h_i - 2c` is a rigid shift of the hydropathy curve and
cannot re-rank residues except at the two termini.

> **Predicted: rho_a and rho_KD agree to within ~0.01 median**, i.e. variant (a) is
> arithmetically equivalent to Kyte-Doolittle (1982) for ranking purposes.

## Analysis specified in advance

- Per-protein Spearman rho, reported as a **distribution across proteins** (median, IQR,
  fraction > 0). Residues are **not** pooled across proteins.
- Baselines: windowed KD alone; distance from nearest terminus.
- Stratified variant: only residues inside contiguous pLDDT > 70 runs of length >= 30;
  proteins with fewer than 30 such residues are dropped from the stratified analysis only.
- Coupling constant `c` swept over a grid rather than fixed, since only the relative weight
  of `R_i` against `h_i` affects a rank correlation.
- Sample: 500 reviewed human proteins, length 100-500, seed 20260724, stratified into
  quintiles by AFDB mean pLDDT so the set spans ordered and disordered proteins.

## What each outcome means

| Result | Reading |
|---|---|
| P1 holds (rho_b < rho_a) | Sign convention in `protein_D` is inverted. One-character fix in Coq, then rerun. |
| P2 holds (stratified rho ~ 0) | The spectral layer is decoration; the model is a hydropathy plot. **Stop before building Tier 2.** |
| P3 holds | Variant (a) provably carries no information beyond KD, confirming the 2%-of-range argument from the axiom bounds. |
| P1 fails (rho_b > rho_a) **and** P2 fails | Contacts carry real signal that survives stratification. Proceed to variant (c) and to proving Gershgorin's circle theorem (T2.1). |

Recording P1-P3 as *expected to hold* means the most likely outcome of this experiment is a
falsification of the model as currently written. That is the point of running it before
committing proof effort.
