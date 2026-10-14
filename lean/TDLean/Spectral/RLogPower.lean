/-
  TDLean.Spectral.RLogPower

  ORACLE: spectral-theory/RLogPower.v

  What is proved (Coq `ln`, `sqrt` → `Real.log`, `Real.sqrt`; they agree on `x > 0`,
  which is the only place they are used):
    * `ln_mono_le`, `ln_nonneg`: monotonicity / nonnegativity of `log`;
    * `ln_le_lin`: `log x ≤ x − 1` for `x > 0` (mathlib `Real.log_le_sub_one_of_pos`);
    * `sqrt_quad`: `√√x · √√x = √x`;
    * `ln_le_4root`: `log x ≤ 4 · √√x` for `x > 0`;
    * `ln_sq_le`: `(log x)² ≤ 16 √x` for `x ≥ 1`;
    * `r_ln2_subquad`: for `c, ε > 0` there is `R₀ > 0` with `c · r · (log r)² ≤ ε r²` for
      all `r ≥ R₀` (explicitly `R₀ = max 1 ((16c/ε)²)`).

  Mathlib identification. `r_ln2_subquad` is the statement
  `(fun r => r * (log r)^2) =o[atTop] (fun r => r^2)` unpacked with an explicit threshold;
  `r_ln2_subquad_isLittleO` derives that little-o form from it.

  Findings. All true as stated; nothing vacuous.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Asymptotics.Defs

namespace TDLean.Spectral.RLogPower

open Real Filter Asymptotics

/-- ORACLE: spectral-theory/RLogPower.v : ln_mono_le. -/
theorem ln_mono_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  Real.log_le_log hx hxy

/-- ORACLE: spectral-theory/RLogPower.v : ln_le_lin. -/
theorem ln_le_lin (x : ℝ) (hx : 0 < x) : log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

/-- ORACLE: spectral-theory/RLogPower.v : sqrt_quad. -/
theorem sqrt_quad (x : ℝ) (_hx : 0 ≤ x) : √(√x) * √(√x) = √x :=
  Real.mul_self_sqrt (Real.sqrt_nonneg x)

/-- ORACLE: spectral-theory/RLogPower.v : ln_le_4root. -/
theorem ln_le_4root (x : ℝ) (hx : 0 < x) : log x ≤ 4 * √(√x) := by
  have hy : 0 < √(√x) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)
  have hln : log x = 4 * log (√(√x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx.le]; ring
  have := ln_le_lin _ hy
  rw [hln]; linarith

/-- ORACLE: spectral-theory/RLogPower.v : ln_nonneg. -/
theorem ln_nonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ log x := Real.log_nonneg hx

/-- ORACLE: spectral-theory/RLogPower.v : ln_sq_le. -/
theorem ln_sq_le (x : ℝ) (hx : 1 ≤ x) : (log x) ^ 2 ≤ 16 * √x := by
  have h4 := ln_le_4root x (by linarith)
  have h0 := ln_nonneg x hx
  have hq := sqrt_quad x (by linarith)
  have hs := Real.sqrt_nonneg (√x)
  nlinarith

/-- ORACLE: spectral-theory/RLogPower.v : r_ln2_subquad. -/
theorem r_ln2_subquad (c eps : ℝ) (hc : 0 < c) (heps : 0 < eps) :
    ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → c * (r * (log r) ^ 2) ≤ eps * r ^ 2 := by
  refine ⟨max 1 ((16 * c / eps) ^ 2), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : (16 * c / eps) ^ 2 ≤ r := le_trans (le_max_right _ _) hr
  have hln := ln_sq_le r hr1
  have hs0 := Real.sqrt_nonneg r
  have hsq : √r * √r = r := Real.mul_self_sqrt (by linarith)
  have hroot : 16 * c / eps ≤ √r := Real.le_sqrt_of_sq_le hr2
  have h16 : 16 * c ≤ eps * √r := by
    rw [div_le_iff₀ heps] at hroot; linarith
  have hstep : c * (r * (log r) ^ 2) ≤ c * (r * (16 * √r)) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact mul_le_mul_of_nonneg_left hln (by linarith)
  have hrs : 0 ≤ r * √r := by positivity
  have hfin : 16 * c * (r * √r) ≤ eps * √r * (r * √r) := mul_le_mul_of_nonneg_right h16 hrs
  have : eps * r ^ 2 = eps * √r * (r * √r) := by rw [pow_two]; nth_rw 1 [← hsq]; ring
  nlinarith

/-- `r_ln2_subquad` in mathlib's little-o form: `r (log r)² = o(r²)`. -/
theorem r_ln2_subquad_isLittleO :
    (fun r : ℝ => r * (log r) ^ 2) =o[atTop] (fun r => r ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro eps heps
  obtain ⟨R0, -, hR⟩ := r_ln2_subquad 1 eps one_pos heps
  filter_upwards [eventually_ge_atTop (max R0 1)] with r hr
  have hR0 : R0 ≤ r := le_trans (le_max_left _ _) hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have h := hR r hR0
  rw [Real.norm_of_nonneg (by have := Real.log_nonneg hr1; positivity),
    Real.norm_of_nonneg (by positivity)]
  linarith

end TDLean.Spectral.RLogPower
