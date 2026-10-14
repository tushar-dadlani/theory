/-
  TDLean.Spectral.CPower

  ORACLE: spectral-theory/CPower.v

  WHAT IS PROVED. The single Rocq result `Cpw_deriv`: for a real base `c > 0`, the power
  `v ↦ c^v` is complex-differentiable in its exponent with `d/dv c^v = ln c · c^v`. (Rocq
  proves it from `Cpw c (w+h) = Cpw c w · e^{h ln c}` and the quadratic exp remainder.)

  MATHLIB IDENTIFICATIONS. `Cpw c v = (c : ℂ) ^ v` for `0 < c` (`CexpFull.Cpw_eq_cpow`), Coq
  `ln c = Real.log c` for `c > 0`, `is_Cderiv ↔ HasDerivAt`. The derivative is mathlib's
  `hasStrictDerivAt_const_cpow` (`Cpw_deriv_cpow`). Since `Cpw c v = exp (v · ln c)` for
  every real `c` (`ln c = 0` for `c ≤ 0`), the transcribed statement holds with no hypothesis
  (`Cpw_deriv_all`); the hypothesis `0 < c` is only needed for the `cpow` reading.

  FINDINGS. True as stated. Axioms: the standard three.
-/
import TDLean.Spectral.CexpFull
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace TDLean.Spectral.CPower

open Complex TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals

/-- `Cpw c v = exp (v · ln c)` with Coq's `ln`; every real `c`. -/
theorem Cpw_eq_exp (c : ℝ) (v : ℂ) : Cpw c v = Complex.exp (v * (ln c : ℂ)) := by
  rw [Cpw, Cexpf_eq]

/-- `Cpw_deriv` with no hypothesis on `c` (Coq's `ln c = 0` for `c ≤ 0`). -/
theorem Cpw_deriv_all (c : ℝ) (w0 : ℂ) :
    HasDerivAt (fun v => Cpw c v) ((ln c : ℂ) * Cpw c w0) w0 := by
  have h : HasDerivAt (fun v : ℂ => v * (ln c : ℂ)) (ln c : ℂ) w0 := by
    simpa using (hasDerivAt_id w0).mul_const (ln c : ℂ)
  have := h.cexp
  simp only [← Cpw_eq_exp] at this
  rw [mul_comm]; exact this

/-- ORACLE: spectral-theory/CPower.v : Cpw_deriv.
    For `0 < c`: `d/dv (c^v) = ln c · c^v` at every `w0` (Coq's `Cpw`, `ln = Real.log`). -/
theorem Cpw_deriv (c : ℝ) (w0 : ℂ) (hc : 0 < c) :
    HasDerivAt (fun v => Cpw c v) ((Real.log c : ℂ) * Cpw c w0) w0 := by
  rw [← ln_of_pos hc]; exact Cpw_deriv_all c w0

/-- mathlib form: `d/dv (c : ℂ)^v = log c · c^v` for `0 < c`
    (mathlib `hasStrictDerivAt_const_cpow`). -/
theorem Cpw_deriv_cpow (c : ℝ) (w0 : ℂ) (hc : 0 < c) :
    HasDerivAt (fun v : ℂ => (c : ℂ) ^ v) ((Real.log c : ℂ) * (c : ℂ) ^ w0) w0 := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have := (hasStrictDerivAt_const_cpow (x := (c : ℂ)) (y := w0) (Or.inl hc0)).hasDerivAt
  rw [← Complex.ofReal_log hc.le, mul_comm] at this
  exact this

/-- The two readings agree: the transcribed derivative is mathlib's. -/
theorem Cpw_deriv_eq_cpow (c : ℝ) (w0 : ℂ) (hc : 0 < c) :
    (Real.log c : ℂ) * Cpw c w0 = (Real.log c : ℂ) * (c : ℂ) ^ w0 := by
  rw [Cpw_eq_cpow hc]

end TDLean.Spectral.CPower
