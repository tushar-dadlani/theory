/-
  TDLean.Spectral.ExpEnclosure

  ORACLE: spectral-theory/ExpEnclosure.v

  WHAT IS PROVED. For `n > 0` and `y = x / n` with `-1 ≤ y < 1`,
  `(1 + x/n)^n ≤ exp x ≤ (1 - x/n)⁻¹^n` (`exp_enclose_real`), from `1 + y ≤ exp y`
  (mathlib `Real.add_one_le_exp`), `exp y ≤ (1 - y)⁻¹` for `y < 1` (`exp_le_inv1`) and
  `exp (n * y) = (exp y)^n` (`exp_INR_pow`, which is mathlib `Real.exp_nat_mul`).

  As a sanity check on the enclosure being *useful*, both endpoints converge to `exp x`
  (`exp_enclose_lower_tendsto`, `exp_enclose_upper_tendsto`, via mathlib
  `Real.tendsto_one_add_div_pow_exp`).

  FINDINGS. All three Rocq results are true as stated; nothing is vacuous. The hypothesis
  `-1 ≤ x/n` is only needed for the lower bound (it makes `1 + x/n ≥ 0` so that `pow` is
  monotone); the upper bound holds with `x/n < 1` alone (`exp_le_inv1_pow`). The Rocq header
  mentions a `Q`-packaged `Iexp`; it is not defined in this file.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace TDLean.Spectral.ExpEnclosure

open Real Filter Topology

/-- ORACLE: spectral-theory/ExpEnclosure.v : exp_INR_pow.
`exp (n * y) = (exp y)^n`; this is mathlib's `Real.exp_nat_mul`. -/
theorem exp_INR_pow (n : ℕ) (y : ℝ) : Real.exp ((n : ℝ) * y) = (Real.exp y) ^ n :=
  Real.exp_nat_mul y n

/-- ORACLE: spectral-theory/ExpEnclosure.v : exp_le_inv1.
`exp y ≤ (1 - y)⁻¹` for `y < 1`. -/
theorem exp_le_inv1 (y : ℝ) (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := by linarith
  rw [le_inv_comm₀ (Real.exp_pos y) hpos, ← Real.exp_neg]
  have := Real.add_one_le_exp (-y)
  linarith

/-- The upper half of the enclosure needs only `x / n < 1`. -/
theorem exp_le_inv1_pow (x : ℝ) (n : ℕ) (hn : 0 < n) (hhi : x / n < 1) :
    Real.exp x ≤ ((1 - x / n)⁻¹) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : Real.exp x = (Real.exp (x / n)) ^ n := by
    rw [← exp_INR_pow]; congr 1; field_simp
  rw [hx]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_inv1 _ hhi) n

/-- ORACLE: spectral-theory/ExpEnclosure.v : exp_enclose_real.
For `0 < n`, `-1 ≤ x/n < 1`: `(1 + x/n)^n ≤ exp x ≤ ((1 - x/n)⁻¹)^n`. -/
theorem exp_enclose_real (x : ℝ) (n : ℕ) (hn : 0 < n) (hlo : -1 ≤ x / n) (hhi : x / n < 1) :
    (1 + x / n) ^ n ≤ Real.exp x ∧ Real.exp x ≤ ((1 - x / n)⁻¹) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : Real.exp x = (Real.exp (x / n)) ^ n := by
    rw [← exp_INR_pow]; congr 1; field_simp
  refine ⟨?_, exp_le_inv1_pow x n hn hhi⟩
  rw [hx]
  refine pow_le_pow_left₀ (by linarith) ?_ n
  have := Real.add_one_le_exp (x / n)
  linarith

/-- The lower endpoint converges to `exp x` (so the enclosure is not merely valid but sharp
in the limit). -/
theorem exp_enclose_lower_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 (Real.exp x)) :=
  Real.tendsto_one_add_div_pow_exp x

/-- The upper endpoint converges to `exp x`: `(1 - x/n)⁻¹^n = ((1 + (-x)/n)^n)⁻¹ → exp(-x)⁻¹`. -/
theorem exp_enclose_upper_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => ((1 - x / n)⁻¹) ^ n) atTop (𝓝 (Real.exp x)) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-x)).inv₀ (Real.exp_pos _).ne'
  rw [Real.exp_neg, inv_inv] at h
  refine h.congr fun n => ?_
  rw [inv_pow, neg_div, ← sub_eq_add_neg]

end TDLean.Spectral.ExpEnclosure
