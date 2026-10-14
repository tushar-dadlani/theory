/-
  TDLean.Spectral.CPowBase

  ORACLE: spectral-theory/CPowBase.v

  What is proved. For the real-base complex power `Cpw x w = exp (w · ln x)` (CexpFull):
  `Re (Cpw x w) = Rpower x (Re w) · cos (Im w · ln x)` and
  `Im (Cpw x w) = Rpower x (Re w) · sin (Im w · ln x)` (every real `x`, Coq's `ln`);
  `d/dy Rpower y c = c · Rpower x (c-1)` at `x > 0`; `Rpower x a / x = Rpower x (a-1)`; and
  the componentwise base derivative `d/dx Cpw x w = w · Cpw x (w-1)` at `x > 0`.

  Transcription. `derivable_pt_lim f x l` is `HasDerivAt f l x` (`CoqReals.derivable_pt_lim_iff`);
  `Rpower`, `ln` are `CoqReals.Rpower`, `CoqReals.ln`; `Cpw` is `CexpFull.Cpw`; `C1` is `1`.

  mathlib identification. For `x > 0`: `Rpower x c = x ^ c` (`Rpower_eq_rpow`) and
  `Cpw x w = (x : ℂ) ^ w` (`Cpw_eq_cpow`). `Rpow_deriv` is `Real.hasDerivAt_rpow_const`
  (used for the proof). The two componentwise derivatives are the real and imaginary parts
  of one complex-valued derivative, proved here first (`Cpw_hasDerivAt`) and stated for
  mathlib's `cpow` as `cpow_ofReal_hasDerivAt`:
  `HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * x ^ (w - 1)) x` for `x > 0`.

  Findings. Correct as stated. `Re_Cpw`, `Im_Cpw` hold for every real `x` only through the
  convention `ln x = 0` for `x ≤ 0` (both sides are then `cos 0 = 1`, `sin 0 = 0`).
  No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TDLean.Spectral.CPowBase

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.EulerFormula

/-- `Rpower y c = y ^ c` for `y` near a positive `x`. -/
theorem Rpower_eventually {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (fun y => Rpower y c) =ᶠ[𝓝 x] fun y => y ^ c :=
  (lt_mem_nhds hx).mono fun _ hy => Rpower_eq_rpow hy c

/-- ORACLE: spectral-theory/CPowBase.v : Rpow_deriv.
    `d/dy (y^c) = c · x^{c-1}` at `x > 0` (mathlib `Real.hasDerivAt_rpow_const`). -/
theorem Rpow_deriv (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => Rpower y c) (c * Rpower x (c - 1)) x := by
  rw [Rpower_eq_rpow hx]
  exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
    (Rpower_eventually hx c)

/-- ORACLE: spectral-theory/CPowBase.v : Re_Cpw. (Every real `x`, Coq's `ln`.) -/
theorem Re_Cpw (x : ℝ) (w : ℂ) :
    (Cpw x w).re = Rpower x w.re * Real.cos (w.im * ln x) := by
  simp [Cpw, Cexpf, Cexp, Rpower, mul_re, mul_im, -ofReal_mul, -ofReal_exp]

/-- ORACLE: spectral-theory/CPowBase.v : Im_Cpw. (Every real `x`, Coq's `ln`.) -/
theorem Im_Cpw (x : ℝ) (w : ℂ) :
    (Cpw x w).im = Rpower x w.re * Real.sin (w.im * ln x) := by
  simp [Cpw, Cexpf, Cexp, Rpower, mul_re, mul_im, -ofReal_mul, -ofReal_exp]

/-- ORACLE: spectral-theory/CPowBase.v : Rpower_pred. -/
theorem Rpower_pred (x a : ℝ) (hx : 0 < x) : Rpower x a * x⁻¹ = Rpower x (a - 1) := by
  rw [Rpower_eq_rpow hx, Rpower_eq_rpow hx, Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]

/-- The complex-valued base derivative: `d/dx Cpw x w = w · Cpw x (w - 1)` at `x > 0`. -/
theorem Cpw_hasDerivAt (x : ℝ) (w : ℂ) (hx : 0 < x) :
    HasDerivAt (fun t => Cpw t w) (w * Cpw x (w - 1)) x := by
  have hev : (fun t => Cpw t w) =ᶠ[𝓝 x] fun t => exp (w * (Real.log t : ℂ)) :=
    (lt_mem_nhds hx).mono fun t ht => by simp [Cpw, Cexpf_eq, ln_of_pos ht]
  have hlog : HasDerivAt (fun t => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have h := ((hlog.const_mul w).cexp)
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Cpw, Cexpf_eq, ln_of_pos hx, sub_mul, one_mul, exp_sub, ← ofReal_exp,
    Real.exp_log hx]
  push_cast
  field_simp

/-- ORACLE: spectral-theory/CPowBase.v : Re_Cpw_deriv. -/
theorem Re_Cpw_deriv (x : ℝ) (w : ℂ) (hx : 0 < x) :
    HasDerivAt (fun t => (Cpw t w).re) (w * Cpw x (w - 1)).re x := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt x (Cpw_hasDerivAt x w hx)
  simpa using this

/-- ORACLE: spectral-theory/CPowBase.v : Im_Cpw_deriv. -/
theorem Im_Cpw_deriv (x : ℝ) (w : ℂ) (hx : 0 < x) :
    HasDerivAt (fun t => (Cpw t w).im) (w * Cpw x (w - 1)).im x := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt x (Cpw_hasDerivAt x w hx)
  simpa using this

/-- The base derivative for mathlib's `cpow`: `d/dx (x : ℂ)^w = w x^{w-1}` at `x > 0`. -/
theorem cpow_ofReal_hasDerivAt (x : ℝ) (w : ℂ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  rw [← Cpw_eq_cpow hx]
  exact (Cpw_hasDerivAt x w hx).congr_of_eventuallyEq
    ((lt_mem_nhds hx).mono fun t ht => (Cpw_eq_cpow ht w).symm)

end TDLean.Spectral.CPowBase
