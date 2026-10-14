/-
  TDLean.Spectral.CExpKernel

  ORACLE: spectral-theory/CExpKernel.v

  WHAT IS PROVED. All eleven Rocq results, for the kernel `cexpzt z t = exp (z t)`
  (`z : ℂ`, `t : ℝ`): the real derivatives of `exp (a u)`, `cos (b u)`, `sin (b u)`; the
  component formula `exp (a + b i) = eᵃ cos b + i eᵃ sin b`; `Re`/`Im` of the kernel;
  `|e^{zt}| = e^{(Re z) t}`; the `t`-derivatives of `Re` and `Im` of the kernel (namely
  `Re (z e^{zt})`, `Im (z e^{zt})`); and continuity in `t`.

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp` (CexpFull.Cexpf_eq), `derivable_pt_lim ↔
  HasDerivAt` (CoqReals), `Ccont ↔ Continuous` (CIntegral2.Ccont_iff), `Cmod = ‖·‖`. The
  component formula is `Complex.exp_re`/`exp_im`; the modulus is `Complex.norm_exp`. The two
  component derivatives are the real and imaginary parts of the single complex-valued
  statement `hasDerivAt_cexpzt : HasDerivAt (fun u : ℝ ↦ exp (z u)) (z exp (z t)) t`
  (`HasDerivAt.cexp` + `HasDerivAt.comp_ofReal`), which the Rocq file could not state.

  FINDINGS. None: every result is true as stated and none is vacuous. The Rocq header says
  `Cexpf` has no derivative lemma in the repository; in mathlib it is `Complex.hasDerivAt_exp`.
  Axioms: the standard three.
-/
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CIntegral2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

namespace TDLean.Spectral.CExpKernel

open Complex

/-! ## linear-argument derivative helpers -/

/-- ORACLE: spectral-theory/CExpKernel.v : dexp_lin. -/
theorem dexp_lin (a t : ℝ) :
    HasDerivAt (fun u => Real.exp (a * u)) (a * Real.exp (a * t)) t := by
  have := ((hasDerivAt_id t).const_mul a).exp
  simpa [mul_comm] using this

/-- ORACLE: spectral-theory/CExpKernel.v : dcos_lin. -/
theorem dcos_lin (b t : ℝ) :
    HasDerivAt (fun u => Real.cos (b * u)) (-Real.sin (b * t) * b) t := by
  have := ((hasDerivAt_id t).const_mul b).cos
  simpa [mul_comm] using this

/-- ORACLE: spectral-theory/CExpKernel.v : dsin_lin. -/
theorem dsin_lin (b t : ℝ) :
    HasDerivAt (fun u => Real.sin (b * u)) (Real.cos (b * t) * b) t := by
  have := ((hasDerivAt_id t).const_mul b).sin
  simpa [mul_comm] using this

/-! ## the kernel `e^{zt}` -/

/-- `cexpzt z t = exp (z t)` (Rocq: `Cexpf (Cmul z (RtoC t))`). -/
noncomputable def cexpzt (z : ℂ) (t : ℝ) : ℂ := exp (z * t)

/-- ORACLE: spectral-theory/CExpKernel.v : Cexpf_mkC. -/
theorem Cexpf_mkC (a b : ℝ) :
    exp (⟨a, b⟩ : ℂ) = ⟨Real.exp a * Real.cos b, Real.exp a * Real.sin b⟩ := by
  apply Complex.ext <;> simp [exp_re, exp_im]

/-- ORACLE: spectral-theory/CExpKernel.v : cexpzt_mkC. -/
theorem cexpzt_mkC (z : ℂ) (t : ℝ) :
    cexpzt z t = ⟨Real.exp (z.re * t) * Real.cos (z.im * t),
      Real.exp (z.re * t) * Real.sin (z.im * t)⟩ := by
  apply Complex.ext <;> simp [cexpzt, exp_re, exp_im]

/-- ORACLE: spectral-theory/CExpKernel.v : Re_cexpzt. -/
theorem Re_cexpzt (z : ℂ) (t : ℝ) :
    (cexpzt z t).re = Real.exp (z.re * t) * Real.cos (z.im * t) := by
  rw [cexpzt_mkC]

/-- ORACLE: spectral-theory/CExpKernel.v : Im_cexpzt. -/
theorem Im_cexpzt (z : ℂ) (t : ℝ) :
    (cexpzt z t).im = Real.exp (z.re * t) * Real.sin (z.im * t) := by
  rw [cexpzt_mkC]

/-- ORACLE: spectral-theory/CExpKernel.v : Cmod_cexpzt. -/
theorem Cmod_cexpzt (z : ℂ) (t : ℝ) : ‖cexpzt z t‖ = Real.exp (z.re * t) := by
  simp [cexpzt, norm_exp]

/-- The complex-valued `t`-derivative: `d/dt e^{zt} = z e^{zt}` (not stated in Rocq). -/
theorem hasDerivAt_cexpzt (z : ℂ) (t : ℝ) :
    HasDerivAt (cexpzt z) (z * cexpzt z t) t := by
  have h : HasDerivAt (fun w : ℂ => exp (z * w)) (exp (z * t) * z) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).const_mul z).cexp.congr_deriv (by simp)
  simpa [cexpzt, mul_comm] using h.comp_ofReal

/-- ORACLE: spectral-theory/CExpKernel.v : Re_cexpzt_deriv. -/
theorem Re_cexpzt_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (cexpzt z u).re) (z * cexpzt z t).re t := by
  simpa using reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexpzt z t)

/-- ORACLE: spectral-theory/CExpKernel.v : Im_cexpzt_deriv. -/
theorem Im_cexpzt_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (cexpzt z u).im) (z * cexpzt z t).im t := by
  simpa using imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexpzt z t)

/-- ORACLE: spectral-theory/CExpKernel.v : Ccont_cexpzt. -/
theorem Ccont_cexpzt (z : ℂ) : Continuous (cexpzt z) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_cexpzt z t).continuousAt

/-- `Ccont_cexpzt` in the Rocq vocabulary (`Ccont`, componentwise). -/
theorem Ccont_cexpzt_coq (z : ℂ) : CIntegral2.Ccont (cexpzt z) :=
  (CIntegral2.Ccont_iff _).2 (Ccont_cexpzt z)

end TDLean.Spectral.CExpKernel
