/-
  TDLean.Spectral.WallisAsymptotics

  ORACLE: spectral-theory/WallisAsymptotics.v

  WHAT IS PROVED. For `Wₙ = ∫₀^{π/2} sinⁿ` (`WallisIntegral.Wallis`), the three Rocq results:
  `Wallis_cross` (`(n+1) Wₙ ≤ (n+2) W_{n+1}`), `Wallis_ratio_cv` (`W_{n+1}/Wₙ → 1`) and
  `Wallis_sq_asymp` (`(n+1) Wₙ² → π/2`). The quantitative bounds the Rocq proofs use are
  stated separately: `Wallis_ratio_err` (`|W_{n+1}/Wₙ − 1| ≤ 1/(n+2)`) and `Wallis_sq_bounds`
  (`π/2 ≤ (n+1) Wₙ² ≤ π/2 + π/(2(n+1))`).

  MATHLIB IDENTIFICATIONS. `Un_cv` is `Tendsto … atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`); the
  `Un_cv` forms are `Wallis_ratio_cv_coq`, `Wallis_sq_asymp_coq`. Both limits were already
  proved in the Lean port of `WallisProduct.v` by a different route
  (`WallisProduct.Wallis_ratio_tendsto_one`, `Wallis_sq_asymptotic`); here they are re-proved
  from the explicit bounds, as in Rocq. `Wallis_isEquivalent`: `Wₙ ~ √(π / (2(n+1)))` as an
  `Asymptotics.IsEquivalent`, the statement the Rocq header gives in prose.

  FINDINGS. All three true as stated; none vacuous. Lean: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.WallisProduct
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TDLean.Spectral.WallisAsymptotics

open Real Filter Topology TDLean.Spectral.WallisIntegral TDLean.Spectral.WallisProduct

/-- ORACLE: spectral-theory/WallisAsymptotics.v : Wallis_cross. -/
theorem Wallis_cross (n : ℕ) : ((n : ℝ) + 1) * Wallis n ≤ ((n : ℝ) + 2) * Wallis (n + 1) := by
  have h := (Wallis_ratio_bounds n).1
  have hp := WallisProduct.Wallis_pos n
  rw [div_le_div_iff₀ (by positivity) hp] at h
  linarith

/-- `|W_{n+1}/Wₙ − 1| ≤ 1/(n+2)`. -/
theorem Wallis_ratio_err (n : ℕ) : |Wallis (n + 1) / Wallis n - 1| ≤ 1 / ((n : ℝ) + 2) := by
  obtain ⟨hlo, hhi⟩ := Wallis_ratio_bounds n
  have heq : 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by
    field_simp; ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- ORACLE: spectral-theory/WallisAsymptotics.v : Wallis_ratio_cv. -/
theorem Wallis_ratio_cv : Tendsto (fun n : ℕ => Wallis (n + 1) / Wallis n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => Wallis_ratio_err n) h0

/-- `Wallis_ratio_cv` in Rocq's `Un_cv` form. -/
theorem Wallis_ratio_cv_coq : CoqReals.Un_cv (fun n => Wallis (n + 1) / Wallis n) 1 :=
  (CoqReals.Un_cv_iff _ _).mpr Wallis_ratio_cv

/-- `π/2 ≤ (n+1) Wₙ² ≤ π/2 + π/(2(n+1))`. -/
theorem Wallis_sq_bounds (n : ℕ) :
    π / 2 ≤ ((n : ℝ) + 1) * Wallis n ^ 2 ∧
      ((n : ℝ) + 1) * Wallis n ^ 2 ≤ π / 2 + π / (2 * ((n : ℝ) + 1)) := by
  have hW := WallisProduct.Wallis_pos n
  have hW' := WallisProduct.Wallis_pos (n + 1)
  have hP := Wallis_product n
  have hm := Wallis_monotone n
  have hc := Wallis_cross n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnW : 0 ≤ ((n : ℝ) + 1) * Wallis n := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hm hnW]
  · have hmm := mul_le_mul_of_nonneg_right hc hnW
    have hrhs : ((n : ℝ) + 2) * Wallis (n + 1) * (((n : ℝ) + 1) * Wallis n) =
        ((n : ℝ) + 2) * (π / 2) := by rw [← hP]; ring
    rw [hrhs] at hmm
    have key : ((n : ℝ) + 1) * (((n : ℝ) + 1) * Wallis n ^ 2) ≤ ((n : ℝ) + 2) * (π / 2) := by
      nlinarith
    have : ((n : ℝ) + 1) * Wallis n ^ 2 ≤ ((n : ℝ) + 2) * (π / 2) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn]; linarith
    calc ((n : ℝ) + 1) * Wallis n ^ 2 ≤ ((n : ℝ) + 2) * (π / 2) / ((n : ℝ) + 1) := this
      _ = π / 2 + π / (2 * ((n : ℝ) + 1)) := by field_simp; ring

/-- ORACLE: spectral-theory/WallisAsymptotics.v : Wallis_sq_asymp. -/
theorem Wallis_sq_asymp :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Wallis n ^ 2) atTop (𝓝 (π / 2)) := by
  have h0 : Tendsto (fun n : ℕ => π / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hup : Tendsto (fun n : ℕ => π / 2 + π / (2 * ((n : ℝ) + 1))) atTop (𝓝 (π / 2)) := by
    simpa using (tendsto_const_nhds (x := π / 2)).add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => (Wallis_sq_bounds n).1) (fun n => (Wallis_sq_bounds n).2)

/-- `Wallis_sq_asymp` in Rocq's `Un_cv` form. -/
theorem Wallis_sq_asymp_coq :
    CoqReals.Un_cv (fun n => ((n : ℝ) + 1) * Wallis n ^ 2) (π / 2) :=
  (CoqReals.Un_cv_iff _ _).mpr Wallis_sq_asymp

/-- `Wₙ ~ √(π / (2(n+1)))`. -/
theorem Wallis_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => Wallis n)
      (fun n : ℕ => √(π / (2 * ((n : ℝ) + 1)))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h : Tendsto (fun n : ℕ => √(((n : ℝ) + 1) * Wallis n ^ 2 / (π / 2))) atTop (𝓝 1) := by
    have := (Wallis_sq_asymp.div_const (π / 2)).sqrt
    rwa [div_self (by positivity), Real.sqrt_one] at this
  refine h.congr fun n => ?_
  have hW := WallisProduct.Wallis_pos n
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [Pi.div_apply]
  rw [show ((n : ℝ) + 1) * Wallis n ^ 2 / (π / 2) = Wallis n ^ 2 / (π / (2 * ((n : ℝ) + 1))) by
    field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hW.le]

end TDLean.Spectral.WallisAsymptotics
