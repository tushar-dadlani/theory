/-
  TDLean.Complexity.Liftoff -- the real analysis of `geometric_complexity.v`, with its three
  Admitted lemmas proved.

  ORACLE: complexity-sat/geometric_complexity.v (base_factor, base_factor_large_lt_half,
          liftoff_constant_exists, geom_decay, geometric_complexity_constant)

  `base_factor α = (7/8)^α · 2(1 − e^{−3α/8})`. The Rocq file proves positivity, `f(0) = 0`,
  continuity, `f < 2` and `f(α) > 1/2` somewhere, and Admits three true statements:
  `base_factor_large_lt_half` (its build-repair comment: "requires an upper bound on exp(1/8)";
  in fact `1 − e^{−x} ≤ 1` suffices, at `α = 25`), `geom_decay` (`rⁿ → 0`), and the master
  theorem `geometric_complexity_constant` (whose part D "cannot establish κ* < α": taking the IVT
  crossing inside `[2, 25]` gives it). All three are proved here, so this is **strengthened**.

  **What it is not.** There is no random 3-SAT model in the Rocq file (no probability space, no
  link from `base_factor` to the expected number of solutions); `S3_empty_in_limit` is literally
  `rⁿ → 0`, and "ι₂₃ polynomial iff P = NP" is a comment. Nothing here is about complexity.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace TDLean.Complexity.Liftoff

open Real Filter Topology

/-- ORACLE: geometric_complexity.v : base_factor. -/
noncomputable def baseFactor (α : ℝ) : ℝ := (7 / 8 : ℝ) ^ α * (2 * (1 - exp (-(3 * α / 8))))

/-- ORACLE: geometric_complexity.v : base_factor_at_zero. -/
theorem baseFactor_zero : baseFactor 0 = 0 := by simp [baseFactor]

/-- ORACLE: geometric_complexity.v : base_factor_continuous. -/
theorem baseFactor_continuous : Continuous baseFactor := by
  unfold baseFactor
  refine Continuous.mul ?_ (continuous_const.mul (continuous_const.sub
    (continuous_exp.comp (by fun_prop))))
  exact continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))

/-- `f(25) ≤ 2 (7/8)^25 < 1/2` (only `1 − e^{−x} ≤ 1` is needed). -/
theorem baseFactor_25_lt : baseFactor 25 < 1 / 2 := by
  have h1 : (7 / 8 : ℝ) ^ (25 : ℝ) = (7 / 8) ^ (25 : ℕ) := by
    rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have he : 0 < exp (-(3 * 25 / 8 : ℝ)) := exp_pos _
  rw [baseFactor, h1]
  have hp : (0 : ℝ) < (7 / 8) ^ (25 : ℕ) := by positivity
  calc (7 / 8 : ℝ) ^ (25 : ℕ) * (2 * (1 - exp (-(3 * 25 / 8))))
      ≤ (7 / 8) ^ (25 : ℕ) * 2 := by
        apply mul_le_mul_of_nonneg_left _ hp.le; linarith
    _ < 1 / 2 := by norm_num

/-- ORACLE: geometric_complexity.v : base_factor_large_lt_half -- Admitted there; proved, at
  `α = 25`. -/
theorem base_factor_large_lt_half : ∃ α : ℝ, α > 0 ∧ baseFactor α < 1 / 2 :=
  ⟨25, by norm_num, baseFactor_25_lt⟩

/-- `f(2) > 1/2` (the Rocq file's `base_factor_above_half`, re-proved): `e^{3/4} ≥ 7/4`. -/
theorem baseFactor_two_gt : 1 / 2 < baseFactor 2 := by
  have h1 : (7 / 8 : ℝ) ^ (2 : ℝ) = 49 / 64 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  have hx : (7 / 4 : ℝ) ≤ exp (3 / 4) := by
    have := add_one_le_exp (3 / 4 : ℝ); linarith
  have he : exp (-(3 * 2 / 8 : ℝ)) ≤ 4 / 7 := by
    rw [show (-(3 * 2 / 8 : ℝ)) = -(3 / 4) by norm_num, exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  rw [baseFactor, h1]; nlinarith

/-- ORACLE: geometric_complexity.v : liftoff_constant_exists -- there with the Admitted lemma;
  here the crossing lies in `(2, 25)`. -/
theorem liftoff_constant_exists : ∃ κ : ℝ, 2 < κ ∧ κ < 25 ∧ baseFactor κ = 1 / 2 := by
  have h25 := baseFactor_25_lt
  have h2 := baseFactor_two_gt
  obtain ⟨κ, ⟨hκ2, hκ25⟩, hκ⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 25)
    baseFactor_continuous.continuousOn ⟨h25.le, h2.le⟩
  refine ⟨κ, lt_of_le_of_ne hκ2 ?_, lt_of_le_of_ne hκ25 ?_, hκ⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- ORACLE: geometric_complexity.v : geom_decay -- Admitted there; `rⁿ → 0` for `0 < r < 1`. -/
theorem geom_decay (r : ℝ) (hr : 0 < r ∧ r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, r ^ n < ε := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).eventually (gt_mem_nhds hε)
  simpa using this

/-- ORACLE: geometric_complexity.v : geometric_complexity_constant -- Admitted there; proved.
  (A) `κ* > 0`, (B) `f(κ*) = 1/2`, (C) for `α > κ*` with `0 < f(α) < 1`, `f(α)ⁿ → 0`,
  (D) some `α > κ*` has `f(α) < 1/2`. Part (C) holds for any `κ*` (it is `geom_decay`). -/
theorem geometric_complexity_constant :
    ∃ κ : ℝ, 0 < κ ∧ baseFactor κ = 1 / 2 ∧
      (∀ α, α > κ → 0 < baseFactor α → baseFactor α < 1 →
        ∀ ε, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, baseFactor α ^ n < ε) ∧
      (∃ α, α > κ ∧ baseFactor α < 1 / 2) := by
  obtain ⟨κ, h2, h25, hκ⟩ := liftoff_constant_exists
  exact ⟨κ, by linarith, hκ, fun α _ h0 h1 ε hε => geom_decay _ ⟨h0, h1⟩ ε hε, 25, h25,
    baseFactor_25_lt⟩

end TDLean.Complexity.Liftoff
