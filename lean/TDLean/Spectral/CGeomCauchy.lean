/-
  TDLean.Spectral.CGeomCauchy

  ORACLE: spectral-theory/CGeomCauchy.v

  What the Rocq file proves (over classical `R`): `geom_cauchy_cv` — if `0 ≤ M` and
  `|u(n+1) - u n| ≤ M (1/2)^n` for all `n`, then there is `l` with `u → l` and
  `|u n - l| ≤ 2M (1/2)^n` for all `n`. (Rocq returns the limit in a `sig`; here `∃`, and
  `geom_cauchy_lim` gives the limit as a term, `limUnder atTop u`.)

  mathlib identifications. This is exactly `cauchySeq_of_le_geometric_two` plus
  `dist_le_of_le_geometric_two_of_tendsto` with `C = 2M`, and `cauchySeq_tendsto_of_complete`
  for completeness of ℝ (Rocq `R_complete`). The statement is proved in an arbitrary
  complete metric space (`geom_cauchy_cv_metric`), of which the ℝ version is an instance.

  Findings. Correct as stated. The hypothesis `0 ≤ M` is redundant (it follows from the
  increment bound at `n = 0`, since `|·| ≥ 0`); `geom_cauchy_cv_metric` drops it.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.CGeomCauchy

open Filter Topology

/-- Geometric-rate completeness in any complete metric space; no sign hypothesis on `M`. -/
theorem geom_cauchy_cv_metric {α : Type*} [MetricSpace α] [CompleteSpace α]
    (u : ℕ → α) (M : ℝ) (h : ∀ n, dist (u (n + 1)) (u n) ≤ M * (1 / 2) ^ n) :
    ∃ l, Tendsto u atTop (𝓝 l) ∧ ∀ n, dist (u n) l ≤ 2 * M * (1 / 2) ^ n := by
  have h2 : ∀ n, dist (u n) (u (n + 1)) ≤ 2 * M / 2 / 2 ^ n := fun n => by
    rw [dist_comm]
    convert h n using 1
    rw [one_div, inv_pow]; ring
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two h2)
  refine ⟨l, hl, fun n => ?_⟩
  convert dist_le_of_le_geometric_two_of_tendsto h2 hl n using 1
  rw [one_div, inv_pow]; ring

/-- ORACLE: spectral-theory/CGeomCauchy.v : geom_cauchy_cv. -/
theorem geom_cauchy_cv (u : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (h : ∀ n, |u (n + 1) - u n| ≤ M * (1 / 2) ^ n) :
    ∃ l : ℝ, Tendsto u atTop (𝓝 l) ∧ ∀ n, |u n - l| ≤ 2 * M * (1 / 2) ^ n :=
  geom_cauchy_cv_metric u M (fun n => by rw [Real.dist_eq]; exact h n)

/-- The limit as a term (`limUnder`), with the same two properties. -/
theorem geom_cauchy_lim (u : ℕ → ℝ) (M : ℝ)
    (h : ∀ n, |u (n + 1) - u n| ≤ M * (1 / 2) ^ n) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      ∀ n, |u n - limUnder atTop u| ≤ 2 * M * (1 / 2) ^ n := by
  obtain ⟨l, hl, hb⟩ := geom_cauchy_cv_metric u M (fun n => by rw [Real.dist_eq]; exact h n)
  rw [hl.limUnder_eq]
  exact ⟨hl, fun n => by rw [← Real.dist_eq]; exact hb n⟩

end TDLean.Spectral.CGeomCauchy
