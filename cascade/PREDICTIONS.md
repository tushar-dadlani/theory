# Predictions derived from the formalisation

Read off `Observable.v`. Every claim below names the assay design that could
falsify it, and none relies on normalised abundances alone.

**Why this file exists.** P2 and P3 were withdrawn on 2026-07-25 because the
statistic they rested on — "% of metabolites lower in cancer" — turned out to be
a near-deterministic function of the global scale difference between sample arms
(`corr = −0.963`). `Observable.P2_not_observable` shows that was not an accident
of those 14 datasets: it is a theorem. Two reference profiles that are
indistinguishable after normalisation give **0%** and **100%** depleted against
the same sample.

So the question this file answers is: given that, what *can* the theory predict?

---

## The dividing line

| Quantity | Observable after normalisation? | Theorem |
|---|---|---|
| Total metabolome scale | **No** | `scale_invisible` |
| "% of metabolites depleted" | **No** | `P2_not_observable`, `depletion_not_obs_invariant` |
| Absence / presence of a metabolite | **Yes** | `absence_observable`, `support_is_observable` |
| Rank order within one sample | **Yes** | `order_observable` |
| Reachability (confinement) | **Yes** | `confinement_observable` |

The rule: **a common multiplicative factor cancels in anything that is a ratio,
an ordering, or a zero test — and destroys anything that is a level.**

Reachability is observable for a specific structural reason: `Tower.reach_iff`
characterises it purely by *support*, and support is exactly the part of a
profile that survives scaling.

---

## Predictions that survive

### A1 — Absence, not depletion

> A break predicts that specific metabolites are **absent** (below detection),
> not that metabolites in general are **reduced**.

- **Observable quantity:** per-metabolite detection rate — the fraction of
  samples in which the feature is detected at all.
- **Direction:** detection rate lower in cancer for metabolites downstream of
  the break; unchanged elsewhere.
- **Assay:** any untargeted platform, *provided detection/non-detection is
  reported rather than imputed.* Most pipelines impute zeros or drop features
  with missing values — which destroys precisely this signal.
- **Falsified if:** detection rates are equal across arms while abundances shift.
- **Basis:** `absence_observable`, `orphan_confines`.

This is the direct replacement for P2, and it is testable on data that already
exists — but only if the raw feature table retains missingness.

### A2 — Absences are hierarchically nested

> The set of absent metabolites is **closed upward under the descent relation**:
> if a metabolite is absent, everything built from it is absent too.

- **Observable quantity:** the absence pattern's structure, against a metabolic
  network (Recon3D / Human-GEM).
- **Test:** for every pair (x, y) with y downstream of x, absence of x should
  imply absence of y. Count violations against a degree-preserving null model.
- **Assay:** untargeted metabolomics with missingness retained, plus a network.
- **Falsified if:** absences are scattered with no more nesting than chance.
- **Basis:** `cascade_upward`, `broken_iff_orphan`.

**This is the sharpest prediction the theory makes, it is novel, and nobody has
tested it.** It is a constraint on the *shape* of the absence pattern rather than
on any single metabolite, so it cannot be produced by a scale artifact — a global
factor cannot create hierarchical nesting.

### A3 — One orphan explains everything

> Every break traces to a single orphaned prime, so the entire absence pattern
> in one tumour should be explicable by **one** deleted reaction.

- **Observable quantity:** minimum number of reaction deletions needed to explain
  the observed absence set.
- **Test:** with a network, search for the smallest deletion set whose downstream
  closure covers the absences. The theory predicts 1 (or very few).
- **Falsified if:** explaining the absences requires many independent deletions —
  which would mean the pattern is not a cascade but diffuse dysregulation.
- **Basis:** `cascade_root`.

### A4 — Class specificity, restated

> Different broken bridges give different **absence patterns**, not different
> depletion magnitudes.

- **Observable quantity:** overlap of absence sets between tumour types.
- **Test:** cluster tumours by absence pattern; the theory predicts clusters
  track the broken reaction, not the organ of origin.
- **Basis:** `broken_iff_orphan` — the pattern is determined by the orphan.

This is the honest replacement for P3. Note it needs no Warburg score, which
removes the hand-assigned independent variable that was the analysis's softest
input.

---

## Predictions that do not survive, and should not be retested

| Claim | Why it cannot be tested |
|---|---|
| "Majority of metabolites depleted in cancer" | `P2_not_observable`. Not a function of observable content. |
| Any claim about total metabolite content per cell | `scale_invisible`, unless the assay does **absolute quantification with a cell-count or volume denominator**. |
| Cross-study comparison of "% depleted" magnitudes | Each study's normalisation sets its own scale, so the quantity is not comparable across studies even in principle. |

**If you want to test a scale-sensitive claim, the assay must be changed, not the
statistics.** Two designs work:

1. **Absolute quantification** — internal standards plus a per-cell or per-mass
   denominator, so total metabolite content is a measured quantity rather than a
   normalisation constant.
2. **Isotope tracing** — ¹³C-glucose into citrate measures flux through the
   acetyl-CoA bridge *directly*, rather than inferring it from pool sizes. This
   tests the mechanism as stated instead of a downstream correlate.

---

## Immediate next step

**A1 and A2 are testable on data already downloaded**, provided the feature
tables are re-fetched with missingness preserved. The `reanalysis/` pipeline
currently drops non-positive values (a deliberate choice in `PREREG_CLR.md` to
avoid imputation degrees of freedom) — for these predictions the zeros are the
signal, so the loading step needs to keep them and treat detection as the
observable.

Pre-register before running, as with the ratio and CLR analyses.
