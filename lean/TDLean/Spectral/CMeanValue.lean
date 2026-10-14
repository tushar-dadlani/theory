/-
  TDLean.Spectral.CMeanValue

  ORACLE: spectral-theory/CMeanValue.v

  WHAT IS PROVED. All five Rocq results: `d/dr (r c) = c` (`dmul_const`); the θ-derivative
  of the arc is `arc'`, componentwise (`dRe_arc_theta`, `dIm_arc_theta`); if `F' = Fp`
  everywhere then the loop integral of `Fp` round the circle `|z| = r` vanishes
  (`circint_Fp_zero`); and the radial chain rule
  `d/dr F(r e^{iθ}) = F'(r e^{iθ}) · e^{iθ}`, componentwise (`Farc_r_deriv`).

  MATHLIB IDENTIFICATIONS. `arc r = circleMap 0 r`, `arc' r = deriv (circleMap 0 r)`,
  `pathint (arc r) (arc' r) f 0 (2π) = ∮ z in C(0, r), f z` for continuous integrands
  (`CPathIntegral`). `circint_Fp_zero` is then `∮ z in C(0, r), Fp z = 0`
  (`circint_Fp_zero_circleIntegral`), mathlib's
  `circleIntegral.integral_eq_zero_of_hasDerivWithinAt'` (which needs `F' = Fp` only on the
  circle). The radial derivative is stated over `ℂ` too (`Farc_r_hasDerivAt`).

  TRANSCRIPTION. Rocq's section hypotheses `CcontC F`, `CcontC Fp` are not used by either
  section theorem, so (as in Rocq, where unused section variables are discarded) they do not
  appear; only `∀ z, F'(z) = Fp z` (`HasDerivAt`) does. The `Ccont` witness of the loop
  integrand is kept as a `Continuous` hypothesis.

  FINDINGS. All true as stated, none vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CPathFTC
import TDLean.Spectral.CWinding
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace TDLean.Spectral.CMeanValue

open Complex TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CPathFTC

/-- ORACLE: spectral-theory/CMeanValue.v : dmul_const. `d/dr (r · c) = c`. -/
theorem dmul_const (c r0 : ℝ) : HasDerivAt (fun r => r * c) c r0 := by
  simpa using (hasDerivAt_id r0).mul_const c

/-- ORACLE: spectral-theory/CMeanValue.v : dRe_arc_theta. -/
theorem dRe_arc_theta (r s : ℝ) : HasDerivAt (fun t => (arc r t).re) (arc' r s).re s :=
  ((hasDerivAt_iff_re_im _ _ s).1 (hasDerivAt_arc r s)).1

/-- ORACLE: spectral-theory/CMeanValue.v : dIm_arc_theta. -/
theorem dIm_arc_theta (r s : ℝ) : HasDerivAt (fun t => (arc r t).im) (arc' r s).im s :=
  ((hasDerivAt_iff_re_im _ _ s).1 (hasDerivAt_arc r s)).2

theorem arc_loop (r : ℝ) : arc r 0 = arc r (2 * Real.pi) := by
  apply Complex.ext <;> simp [arc]

/-- ORACLE: spectral-theory/CMeanValue.v : circint_Fp_zero.
    If `F' = Fp` everywhere, `∫₀^{2π} Fp (arc r u) · arc' r u du = 0`. -/
theorem circint_Fp_zero (F Fp : ℂ → ℂ) (HFhol : ∀ z, HasDerivAt F (Fp z) z) (r : ℝ)
    (Hf : Continuous fun u => Fp (arc r u) * arc' r u) :
    pathint (arc r) (arc' r) Fp 0 (2 * Real.pi) = 0 := by
  rw [pathint_eq ((Ccont_iff _).2 Hf)]
  exact pathint_primitive_loop F Fp (arc r) (arc' r) Hf 0 (2 * Real.pi)
    (by positivity) (arc_loop r) (fun s _ _ => HFhol _) (fun s _ _ => dRe_arc_theta r s)
    (fun s _ _ => dIm_arc_theta r s)

/-- mathlib form: `∮ z in C(0, r), Fp z = 0` when `Fp` has a primitive `F` (here everywhere;
    mathlib needs it only on the circle). -/
theorem circint_Fp_zero_circleIntegral (F Fp : ℂ → ℂ) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (r : ℝ) : (∮ z in C(0, r), Fp z) = 0 :=
  circleIntegral.integral_eq_zero_of_hasDerivWithinAt' fun z _ => (HFhol z).hasDerivWithinAt

/-- The radial path `r ↦ arc r t` has derivative `(cos t, sin t) = e^{it}`. -/
theorem hasDerivAt_arc_radial (t r0 : ℝ) :
    HasDerivAt (fun r => arc r t) ⟨Real.cos t, Real.sin t⟩ r0 := by
  rw [hasDerivAt_iff_re_im]
  exact ⟨by simpa [arc] using dmul_const (Real.cos t) r0,
    by simpa [arc] using dmul_const (Real.sin t) r0⟩

/-- The radial chain rule over `ℂ`: `d/dr F(arc r t) = F'(arc r t) · (cos t, sin t)`. -/
theorem Farc_r_hasDerivAt (F Fp : ℂ → ℂ) (HFhol : ∀ z, HasDerivAt F (Fp z) z) (r0 t : ℝ) :
    HasDerivAt (fun r => F (arc r t)) (Fp (arc r0 t) * ⟨Real.cos t, Real.sin t⟩) r0 :=
  hasDerivAt_comp_path (HFhol _) (hasDerivAt_arc_radial t r0)

/-- `(cos t, sin t) = e^{it}`. -/
theorem cos_sin_eq_exp (t : ℝ) : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp (t * I) := by
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- ORACLE: spectral-theory/CMeanValue.v : Farc_r_deriv.
    The radial chain rule, componentwise. -/
theorem Farc_r_deriv (F Fp : ℂ → ℂ) (HFhol : ∀ z, HasDerivAt F (Fp z) z) (r0 t : ℝ) :
    HasDerivAt (fun r => (F (arc r t)).re) (Fp (arc r0 t) * ⟨Real.cos t, Real.sin t⟩).re r0
    ∧ HasDerivAt (fun r => (F (arc r t)).im)
        (Fp (arc r0 t) * ⟨Real.cos t, Real.sin t⟩).im r0 :=
  (hasDerivAt_iff_re_im _ _ r0).1 (Farc_r_hasDerivAt F Fp HFhol r0 t)

end TDLean.Spectral.CMeanValue
