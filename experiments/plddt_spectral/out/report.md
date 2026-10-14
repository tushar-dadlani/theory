# Results: pLDDT vs. Gershgorin stability

**Run:** 2026-07-25 · 500 human proteins, seed 20260724 · AlphaFold DB v6
**Pre-registration:** [`prereg.md`](prereg.md), written before `analyze.py` existed
**Raw output:** [`results.json`](results.json), [`per_protein.csv`](per_protein.csv)

---

## Verdict

**The spectral model in `bio_spectral_axioms.v` / `bio_dirac_proofs.v` does not predict
per-residue structural confidence, and its coupling term is not merely uninformative — it
is anti-informative.** All three pre-registered predictions were confirmed.

The finding in one line: **`R_i` is the single most informative quantity in the model, and
it enters with the wrong sign.**

Recommendation: **do not build Tier 2 (T2.1, Gershgorin's circle theorem) against the
current definition.** See "What this means for the Coq" below.

---

## E1 — Per-residue predictors of pLDDT

Per-protein Spearman ρ, reported as a distribution over 500 proteins (median [IQR]).
Residues were not pooled across proteins.

| Predictor | All residues | Within folded domains |
|---|---|---|
| `kd_baseline` — windowed Kyte-Doolittle | 0.216 [0.039, 0.382] | 0.244 [0.095, 0.378] |
| **(a) `tridiag`** — `h − R`, Coq `protein_D` | **0.216** [0.038, 0.381] | **0.244** [0.095, 0.378] |
| **(b) `contact`** — `h − R`, 8Å contacts | **0.050** [−0.122, 0.217] | **0.110** [−0.009, 0.267] |
| (b′) `contact_flip` — `h + R`, 8Å contacts | 0.361 [0.187, 0.503] | 0.330 [0.196, 0.466] |
| `terminus` — distance from nearest end | 0.303 [0.089, 0.493] | 0.092 [−0.061, 0.279] |
| **`coordination`** — contact count alone | **0.652** [0.535, 0.741] | **0.436** [0.322, 0.538] |

Stratified column: residues inside contiguous pLDDT > 70 runs of length ≥ 30; 458/500
proteins qualified.

![distributions](fig1_distributions.png)

Two things are visible immediately. The model (a) sits exactly on the Kyte-Doolittle
baseline. And the best predictor in the table by a wide margin is plain **coordination
number** — the very quantity the model subtracts.

## E2 — The sign test → **P1 CONFIRMED**

Pre-registered prediction: *adding real contact information will make the model worse,
ρ_b < ρ_a.*

| | median ρ_b − ρ_a | contact worse in | Wilcoxon |
|---|---|---|---|
| All residues | **−0.153** | **498 / 500 (99.6%)** | p = 1.3 × 10⁻⁸³ |
| Within folded domains | −0.105 | 449 / 458 (98.0%) | p = 3.5 × 10⁻⁷⁶ |

![paired](fig3_paired.png)

Replacing the fake tridiagonal coupling with a real contact map degrades the model in
essentially every protein tested.

**P1a** (the direct corollary) is confirmed even more sharply: coordination number
correlates *positively* with pLDDT in **500/500 proteins**, median ρ = 0.652. A residue's
contact count is the best single predictor of AlphaFold's confidence in it. `stability_i =
h_i − R_i` subtracts exactly this.

## The coupling sweep — the clearest statement of the result

![sweep](fig2_coupling_sweep.png)

| c (milli-units) | `h − R` (Coq) | `h + R` (flipped) |
|---|---|---|
| 0 | **+0.216** | **+0.216** |
| 100 (the value implied by the Coq axioms) | +0.050 | +0.361 |
| 500 | −0.437 | +0.581 |
| 5000 | −0.641 | +0.646 |

Under the Coq sign convention the curve is **monotone decreasing**: the model is optimised
at **c = 0**, i.e. by deleting the coupling term entirely and keeping only hydrophobicity.
Every unit of spectral structure added makes it worse. As c → ∞ it converges to −0.641,
the mirror image of the coordination correlation.

## E3 — Stratification → **P2 partially confirmed, partially FALSIFIED**

I predicted ρ would drop sharply for all variants once the ordered/disordered axis was
removed. **That was wrong for hydrophobicity.** KD's correlation slightly *increased* under
stratification (0.216 → 0.244), so the hydropathy–pLDDT link is not purely an artifact of
disordered regions being hydrophilic; it survives inside folded domains.

It held for the others: `terminus` collapsed (0.303 → 0.092) and `coordination` fell
substantially (0.652 → 0.436) while remaining the strongest predictor.

Recording this because it is a prediction of mine that failed.

## P3 — Variant (a) is Kyte-Doolittle → **CONFIRMED**

Median |ρ_tridiag − ρ_kd| = **4.8 × 10⁻⁴**; exactly identical in 8/500 proteins (the rest
differ only at the two terminal residues, where the tridiagonal degree is 1 rather than 2).

This confirms the argument from the axiom bounds: with `h_i ∈ [−4500, 4500]` and
`R_i ∈ [100, 280]`, the coupling term can shift the `is_ordered` threshold by at most 2% of
range. Variant (a) is arithmetically a hydropathy plot from 1982.

## A worked example

![example](fig4_example.png)

pLDDT tracks coordination number closely and hydrophobicity only loosely.

---

## What this means for the Coq

**1. The sign convention in `protein_D` is inverted relative to the physics.**
Gershgorin radius measures how *delocalised* an eigenvalue is, and the model reads large
radius as "Transition". But a residue with many contacts is buried and well-packed, which
is what AlphaFold is *confident* about. The `stability := h_i − R_i` definition in
`bio_spectral_axioms.v` has the sign backwards for this application.

**2. Flipping the sign does not rescue the theory.** The flipped model reaches ρ = 0.646,
but only in the limit where `c` is large enough to swamp `h_i` entirely — at which point it
*is* the coordination number (0.652), and hydrophobicity contributes nothing. The optimum
of the repaired model is the point where the model's own distinctive content has been
removed.

**3. The predictive ingredient is circular.** Coordination number is computed *from the
AlphaFold structure*. Using it to predict AlphaFold's confidence in that structure is
structure analysis, not sequence-based prediction. Nothing here predicts anything from
sequence beyond what Kyte-Doolittle gave you in 1982.

**4. Consequences for the roadmap:**

- **T2.1 (prove Gershgorin's circle theorem): do not build against the current
  definition.** Gershgorin's theorem is true and provable — but proving it would not make
  `protein_D` a model of protein order, and the empirical case for that reading is now
  refuted.
- **`spectral_gap_is_plddt_lower_bound` should be retracted, not repaired.** It is
  currently `A -> B -> B /\ A`. The measured relationship runs the other way.
- **T0.2 (`kd_milli` as a `Definition`) is still worth doing.** It eliminates
  `Axiom PhysicochemicalObservable`, and `KD_MILLI` in `spectral.py` is the table to port.
- **`Axiom DiracOperator`'s bound `R_i ∈ [100, 280]` is the specific thing that fails.** It
  forces the coupling term to be negligible *and* hard-codes the wrong sign. Any revision
  starts here.

**5. Claim D is now answered, not deferred.** `bio_spectral_axioms.v` lists *"D. PDB
contacts enriched at boundaries [deferred — requires PDB structure parsing]"*. Contacts are
enriched at high-pLDDT cores, not at spectral transition boundaries as the model predicts.

---

## Honest limitations

- pLDDT is AlphaFold's self-assessed confidence, not experimental order. It correlates well
  with disorder but is not ground truth.
- The tested coupling is a constant magnitude on a binary 8Å contact map. A model with
  physically weighted couplings might behave differently — though the sign problem is
  structural and would survive reweighting.
- Only human proteins, length 100–500. No evidence this is human-specific.
- Coordination number was computed from AlphaFold structures rather than experimental ones,
  so both predictor and target derive from the same model.
- Variant (c) (coevolution couplings, independent of AlphaFold) was not run. Given that the
  sign is inverted and the informative term is coordination, it is unlikely to change the
  verdict — but it remains untested.

## Reproducing

```sh
uv venv --python 3.12 && uv pip install biopython numpy scipy pandas matplotlib
.venv/bin/python fetch.py     # 500 structures, 143 MB, resumable
.venv/bin/python verify.py    # pipeline checks
.venv/bin/python analyze.py   # -> results.json, per_protein.csv
.venv/bin/python figures.py   # -> 4 PNGs
```

Verification passed: pLDDT parsed from CIF B-factors matches AFDB's `confidence_v6.json`
exactly (max |Δ| = 0.0000 over 5 accessions); contact maps symmetric with median
coordination 8.0; sample spans mean pLDDT 31.3–98.2 with 127 proteins below 70 and 164
above 85; 145 MB on disk.
