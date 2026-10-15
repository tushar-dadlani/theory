/-
  TDLean.Spectral.ZetaCrit

  ORACLE: spectral-theory/ZetaCrit.v

  WHAT THE ROCQ FILE PROVES. With `crit t = ½ + t i`, `Dt t = ¼ + t²`, `gC s x = x^{−s}` and
  `GC s x = x^{1−s}/(1 − s)` (`CZetaTerm`), and Rocq's `ln` (every real `x`):
  `0 < Dt t` (`Dt_pos`); `Re gC = e^{−ln x/2} cos(t ln x)`, `Im gC = −e^{−ln x/2} sin(t ln x)`
  (`Re_gC_crit`, `Im_gC_crit`); `Re GC = e^{ln x/2}(cos · ½/D + sin · t/D)` and
  `Im GC = e^{ln x/2}(cos · t/D − sin · ½/D)` (`Re_GC_crit`, `Im_GC_crit`).
  All 5 Rocq results and the definition `Dt` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Dt_eq_normSq`: `Dt t = |crit t|² = |1 − crit t|²` (mathlib `Complex.normSq`).
  * `gC_crit_eq_cpow`: for `x > 0`, `gC (crit t) x = (x : ℂ)^{−(½ + t i)}`, and there
    `e^{−ln x/2} = x^{−1/2}` (`exp_neg_half_ln`).

  FINDINGS. All true as stated; pure algebra of `exp`, `cos`, `sin` (these are the real and
  imaginary parts of the Euler–Maclaurin ingredients on the critical line, used for interval
  evaluation of `ζ(½ + it)` elsewhere). Nothing here is about ζ's zeros.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CPowBase
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CoherenceSingularity

namespace TDLean.Spectral.ZetaCrit

open Complex
open TDLean.Spectral.CoqReals (ln ln_of_pos Rpower)
open TDLean.Spectral.CZetaTerm (gC GC)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq)

/-- ORACLE (definition): spectral-theory/ZetaCrit.v : Dt. `¼ + t²`. -/
noncomputable def Dt (t : ℝ) : ℝ := 4⁻¹ + t ^ 2

/-- ORACLE: spectral-theory/ZetaCrit.v : Dt_pos. -/
theorem Dt_pos (t : ℝ) : 0 < Dt t := by unfold Dt; positivity

/-- `Dt t = |½ + t i|² = |1 − (½ + t i)|²`. -/
theorem Dt_eq_normSq (t : ℝ) : Dt t = normSq (crit t) ∧ Dt t = normSq (1 - crit t) := by
  constructor <;> (rw [Dt, normSq_apply]; simp [crit]; ring)

/-- ORACLE: spectral-theory/ZetaCrit.v : Re_gC_crit.
`Re x^{−(½+it)} = e^{−ln x/2} cos(t ln x)`. -/
theorem Re_gC_crit (t x : ℝ) :
    (gC (crit t) x).re = Real.exp (-2⁻¹ * ln x) * Real.cos (t * ln x) := by
  rw [gC, CPowBase.Re_Cpw]
  simp [crit, Rpower, neg_mul, Real.cos_neg]

/-- ORACLE: spectral-theory/ZetaCrit.v : Im_gC_crit.
`Im x^{−(½+it)} = −e^{−ln x/2} sin(t ln x)`. -/
theorem Im_gC_crit (t x : ℝ) :
    (gC (crit t) x).im = -(Real.exp (-2⁻¹ * ln x) * Real.sin (t * ln x)) := by
  rw [gC, CPowBase.Im_Cpw]
  simp [crit, Rpower, neg_mul, Real.sin_neg]

/-- ORACLE: spectral-theory/ZetaCrit.v : Re_GC_crit.
`Re x^{1−s}/(1−s) = e^{ln x/2}(cos(t ln x) · ½/D + sin(t ln x) · t/D)`, `s = ½ + it`. -/
theorem Re_GC_crit (t x : ℝ) :
    (GC (crit t) x).re = Real.exp (2⁻¹ * ln x) *
      (Real.cos (t * ln x) * (2⁻¹ / Dt t) + Real.sin (t * ln x) * (t / Dt t)) := by
  rw [GC, mul_re, CPowBase.Re_Cpw, CPowBase.Im_Cpw, inv_re, inv_im, normSq_apply]
  simp [crit, Rpower, Dt, Real.cos_neg, Real.sin_neg]
  norm_num
  ring

/-- ORACLE: spectral-theory/ZetaCrit.v : Im_GC_crit.
`Im x^{1−s}/(1−s) = e^{ln x/2}(cos(t ln x) · t/D − sin(t ln x) · ½/D)`, `s = ½ + it`. -/
theorem Im_GC_crit (t x : ℝ) :
    (GC (crit t) x).im = Real.exp (2⁻¹ * ln x) *
      (Real.cos (t * ln x) * (t / Dt t) - Real.sin (t * ln x) * (2⁻¹ / Dt t)) := by
  rw [GC, mul_im, CPowBase.Re_Cpw, CPowBase.Im_Cpw, inv_re, inv_im, normSq_apply]
  simp [crit, Rpower, Dt, Real.cos_neg, Real.sin_neg]
  norm_num
  ring

/-- For `x > 0`, `gC (crit t) x = (x : ℂ)^{−(½ + t i)}` (mathlib `cpow`). -/
theorem gC_crit_eq_cpow (t : ℝ) {x : ℝ} (hx : 0 < x) :
    gC (crit t) x = (x : ℂ) ^ (-(1 / 2 + t * I)) := by
  rw [gC, CexpFull.Cpw_eq_cpow hx, crit_eq]

/-- For `x > 0`, `e^{−ln x/2} = x^{−1/2}` (mathlib `rpow`). -/
theorem exp_neg_half_ln {x : ℝ} (hx : 0 < x) : Real.exp (-2⁻¹ * ln x) = x ^ (-(1 / 2 : ℝ)) := by
  rw [ln_of_pos hx, Real.rpow_def_of_pos hx]; ring_nf

end TDLean.Spectral.ZetaCrit
