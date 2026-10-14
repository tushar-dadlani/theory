/-
  TDLean.Spectral.CDerivLine

  ORACLE: spectral-theory/CDerivLine.v

  (Ported because `CSegCoV.v` requires it.)

  What the Rocq file proves. If `F` has complex derivative `d` at the point `z + t h` of the
  complex line through `z` in direction `h`, then the real and imaginary parts of
  `u ↦ F (z + u h)` (`u` real) are differentiable at `t` with derivatives `Re (d h)` and
  `Im (d h)` (`is_Cderiv_line_Re`, `is_Cderiv_line_Im`); plus the component identities
  `Re (r c) = r Re c`, `Im (r c) = r Im c`, `Re (a - b) = Re a - Re b`, `Im (a - b) = …`.

  mathlib identification. `is_Cderiv ↔ HasDerivAt` (Holomorphic), `derivable_pt_lim ↔
  HasDerivAt` (CoqReals). The line restriction is `HasDerivAt.comp_ofReal`; the real part
  is `HasDerivAt.real_of_complex`'s mechanism, and both components follow from composing
  with the real-linear maps `Complex.reCLM`, `Complex.imCLM`.

  Findings. None.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.Complex.RealDeriv

namespace TDLean.Spectral.CDerivLine

open Complex

/-- ORACLE: spectral-theory/CDerivLine.v : Re_RtoC_mul. -/
theorem Re_RtoC_mul (r : ℝ) (c : ℂ) : ((r : ℂ) * c).re = r * c.re := re_ofReal_mul r c

/-- ORACLE: spectral-theory/CDerivLine.v : Im_RtoC_mul. -/
theorem Im_RtoC_mul (r : ℝ) (c : ℂ) : ((r : ℂ) * c).im = r * c.im := im_ofReal_mul r c

/-- ORACLE: spectral-theory/CDerivLine.v : Re_Cminus. -/
theorem Re_Cminus (a b : ℂ) : (a - b).re = a.re - b.re := sub_re a b

/-- ORACLE: spectral-theory/CDerivLine.v : Im_Cminus. -/
theorem Im_Cminus (a b : ℂ) : (a - b).im = a.im - b.im := sub_im a b

/-- The restriction of `F` to the real line `u ↦ z + u h`. -/
theorem hasDerivAt_line {F : ℂ → ℂ} {z h d : ℂ} {t : ℝ} (hF : HasDerivAt F d (z + t * h)) :
    HasDerivAt (fun u : ℝ => F (z + u * h)) (d * h) t := by
  have hl : HasDerivAt (fun w : ℂ => z + w * h) h (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const h).const_add z
  exact (hF.comp (t : ℂ) hl).comp_ofReal

/-- ORACLE: spectral-theory/CDerivLine.v : is_Cderiv_line_Re. -/
theorem is_Cderiv_line_Re {F : ℂ → ℂ} {z h d : ℂ} {t : ℝ} (hF : HasDerivAt F d (z + t * h)) :
    HasDerivAt (fun u : ℝ => (F (z + u * h)).re) (d * h).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line hF)
  simpa using this

/-- ORACLE: spectral-theory/CDerivLine.v : is_Cderiv_line_Im. -/
theorem is_Cderiv_line_Im {F : ℂ → ℂ} {z h d : ℂ} {t : ℝ} (hF : HasDerivAt F d (z + t * h)) :
    HasDerivAt (fun u : ℝ => (F (z + u * h)).im) (d * h).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line hF)
  simpa using this

end TDLean.Spectral.CDerivLine
