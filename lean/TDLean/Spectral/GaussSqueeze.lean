/-
  TDLean.Spectral.GaussSqueeze

  ORACLE: spectral-theory/GaussSqueeze.v

  WHAT IS PROVED. The pointwise flanks of the Gaussian: for `n > 0`,
  * `(1 - x²/n)^n ≤ exp (-x²)` when `x² ≤ n` (`gauss_lower_pt`);
  * `exp (-x²) ≤ ((1 + x²/n)^n)⁻¹` for all `x` (`gauss_upper_pt`);
  both from `1 + s ≤ exp s` (mathlib `Real.add_one_le_exp`) and
  `(exp a)^n = exp (n a)` (`exp_pow_nat`, i.e. mathlib `Real.exp_nat_mul` reversed).
  As a check that the squeeze closes, both flanks tend to `exp (-x²)` as `n → ∞`
  (`gauss_lower_tendsto`, `gauss_upper_tendsto`).

  FINDINGS. All three Rocq results are true as stated. The Rocq file states `0 < INR n`
  (equivalent to `0 < n`). Its header's integral identities (`∫₀^√n (1-x²/n)ⁿ = √n·W_{2n+1}`
  etc.) are commentary, not theorems, and are not ported. The squeeze's integral target is
  in mathlib as `integral_gaussian` (not needed here).
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace TDLean.Spectral.GaussSqueeze

open Real Filter Topology

/-- ORACLE: spectral-theory/GaussSqueeze.v : exp_pow_nat.
`(exp a)^n = exp (n a)`. -/
theorem exp_pow_nat (a : ℝ) (n : ℕ) : (Real.exp a) ^ n = Real.exp ((n : ℝ) * a) :=
  (Real.exp_nat_mul a n).symm

/-- ORACLE: spectral-theory/GaussSqueeze.v : gauss_lower_pt.
`(1 - x²/n)^n ≤ exp (-x²)` for `0 < n` and `x² ≤ n`. -/
theorem gauss_lower_pt (n : ℕ) (x : ℝ) (hn : 0 < (n : ℝ)) (hx : x ^ 2 ≤ n) :
    (1 - x ^ 2 / n) ^ n ≤ Real.exp (-x ^ 2) := by
  have ht1 : x ^ 2 / n ≤ 1 := (div_le_one hn).2 hx
  have hexp : (Real.exp (-(x ^ 2 / n))) ^ n = Real.exp (-x ^ 2) := by
    rw [exp_pow_nat]; congr 1; field_simp
  rw [← hexp]
  refine pow_le_pow_left₀ (by linarith) ?_ n
  have := Real.add_one_le_exp (-(x ^ 2 / n))
  linarith

/-- ORACLE: spectral-theory/GaussSqueeze.v : gauss_upper_pt.
`exp (-x²) ≤ ((1 + x²/n)^n)⁻¹` for `0 < n` and all `x`. -/
theorem gauss_upper_pt (n : ℕ) (x : ℝ) (hn : 0 < (n : ℝ)) :
    Real.exp (-x ^ 2) ≤ ((1 + x ^ 2 / n) ^ n)⁻¹ := by
  have ht0 : 0 ≤ x ^ 2 / n := div_nonneg (sq_nonneg x) hn.le
  have hexp : (Real.exp (-(x ^ 2 / n))) ^ n = Real.exp (-x ^ 2) := by
    rw [exp_pow_nat]; congr 1; field_simp
  rw [← hexp, ← inv_pow]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
  rw [Real.exp_neg]
  refine inv_anti₀ (by linarith) ?_
  have := Real.add_one_le_exp (x ^ 2 / n)
  linarith

/-- The lower flank converges to `exp (-x²)`. -/
theorem gauss_lower_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (1 - x ^ 2 / n) ^ n) atTop (𝓝 (Real.exp (-x ^ 2))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-x ^ 2)).congr fun n => ?_
  rw [neg_div, ← sub_eq_add_neg]

/-- The upper flank converges to `exp (-x²)`. -/
theorem gauss_upper_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => ((1 + x ^ 2 / n) ^ n)⁻¹) atTop (𝓝 (Real.exp (-x ^ 2))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (x ^ 2)).inv₀ (Real.exp_pos _).ne'
  rwa [← Real.exp_neg] at h

end TDLean.Spectral.GaussSqueeze
