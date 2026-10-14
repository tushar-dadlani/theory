/-
  TDLean.Spectral.WallisProduct

  ORACLE: spectral-theory/WallisProduct.v

  WHAT IS PROVED. For `Wₙ = ∫₀^{π/2} sinⁿ` (`WallisIntegral.Wallis`): `0 < Wₙ`,
  `W_{n+1} ≤ Wₙ`, the exact product `(n+1)·Wₙ·W_{n+1} = π/2`, and the ratio bounds
  `(n+1)/(n+2) ≤ W_{n+1}/Wₙ ≤ 1`. Beyond the Coq file (its stated "next step"):
  `W_{n+1}/Wₙ → 1` (`Wallis_ratio_tendsto_one`) and `(n+1)·Wₙ² → π/2`
  (`Wallis_sq_asymptotic`).

  MATHLIB IDENTIFICATIONS. `Wallis_pos` is `WallisIntegral.Wallis_pos` (from mathlib's
  `integral_sin_pow_pos`); `Wallis_monotone` is `intervalIntegral.integral_mono_on`;
  `WallisIntegral.W_eq_Wallis_ratio` links `W_{2k+1}/W_{2k}` to `Real.Wallis.W k`, whose
  limit is mathlib's Wallis product `Real.tendsto_prod_pi_div_two`.

  FINDINGS. All statements are true as stated.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.WallisIntegral
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

namespace TDLean.Spectral.WallisProduct

open Real Filter Topology TDLean.Spectral.WallisIntegral

/-- ORACLE: spectral-theory/WallisProduct.v : Wallis_pos. -/
theorem Wallis_pos (n : ℕ) : 0 < Wallis n := WallisIntegral.Wallis_pos n

/-- ORACLE: spectral-theory/WallisProduct.v : Wallis_monotone. -/
theorem Wallis_monotone (n : ℕ) : Wallis (n + 1) ≤ Wallis n := by
  unfold Wallis
  apply intervalIntegral.integral_mono_on (by positivity)
    ((cont_sin_pow _).intervalIntegrable _ _) ((cont_sin_pow _).intervalIntegrable _ _)
  intro x hx
  have h0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have h1 : sin x ≤ 1 := sin_le_one x
  simp only [sin_pow, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h0 n) h1

/-- ORACLE: spectral-theory/WallisProduct.v : Wallis_product. `(n+1)·Wₙ·W_{n+1} = π/2`. -/
theorem Wallis_product (n : ℕ) : ((n : ℝ) + 1) * Wallis n * Wallis (n + 1) = π / 2 := by
  induction n with
  | zero => simp [Wallis_0, Wallis_1]
  | succ n ih =>
    rw [Wallis_rec n, ← ih]
    push_cast
    field_simp
    ring

/-- ORACLE: spectral-theory/WallisProduct.v : Wallis_ratio_bounds. -/
theorem Wallis_ratio_bounds (n : ℕ) :
    ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ Wallis (n + 1) / Wallis n ∧
      Wallis (n + 1) / Wallis n ≤ 1 := by
  have hp := Wallis_pos n
  constructor
  · rw [div_le_div_iff₀ (by positivity) hp]
    have h := Wallis_monotone (n + 1)
    rw [Wallis_rec n] at h
    push_cast at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith
  · rw [div_le_one hp]; exact Wallis_monotone n

/-- The ratio `W_{n+1}/Wₙ` tends to `1` (squeeze between the bounds). -/
theorem Wallis_ratio_tendsto_one :
    Tendsto (fun n : ℕ => Wallis (n + 1) / Wallis n) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    field_simp; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (Wallis_ratio_bounds n).1) (fun n => (Wallis_ratio_bounds n).2)

/-- `(n+1)·Wₙ² → π/2`: `Wₙ² ~ π/(2n)`. -/
theorem Wallis_sq_asymptotic :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Wallis n ^ 2) atTop (𝓝 (π / 2)) := by
  have h := (tendsto_const_nhds (x := π / 2)).div Wallis_ratio_tendsto_one one_ne_zero
  rw [div_one] at h
  refine h.congr fun n => ?_
  have hp := Wallis_pos n
  have hq := Wallis_pos (n + 1)
  change π / 2 / (Wallis (n + 1) / Wallis n) = _
  rw [← Wallis_product n]
  field_simp

end TDLean.Spectral.WallisProduct
