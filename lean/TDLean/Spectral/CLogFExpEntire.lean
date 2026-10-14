/-
  TDLean.Spectral.CLogFExpEntire

  ORACLE: spectral-theory/CLogFExpEntire.v

  WHAT IS PROVED. The global version of wave 13's `CLogFExp.logF_exp` (`logF_exp_entire`): if
  `F` has derivative `Fp` at every `z ∈ ℂ`, `Fp` is entire, `F` has no zero and `Fp/F` is
  `CcontC`, then there are `G` and a constant `Cc` with `G' = Fp/F` everywhere and
  `F = Cc · e^{G}` on all of `ℂ`. Route (as in Rocq): `G` is the entire primitive of `Fp/F`
  (`CPrimitiveEntire.primitive_entire`), `F · e^{−G}` has derivative `0`
  (`CLogFExp.hasDerivAt_mul_exp_neg`), hence is constant (`CDerivConst.Cderiv0_const_mathlib`
  on the convex set `univ`; Rocq uses the disc of radius `|z| + 1`, which is the same).
  The one Rocq result is ported.

  MATHLIB IDENTIFICATIONS. `is_Cderiv` is `HasDerivAt`, `Cexpf` is `Complex.exp`, "entire" is
  `Differentiable ℂ` (`CHoloCcontC.forall_hasDerivAt_iff_differentiable`). With the constant
  absorbed (`Cc = exp (log Cc)`, `Cc ≠ 0`), the theorem is: an entire zero-free function is
  `exp ∘ G` with `G` entire (`exists_log_entire`, hypotheses `Differentiable ℂ F` and `F ≠ 0`
  only; mathlib has no direct statement). Its consequence `log ‖F‖ = Re G` (`log_norm_eq_re`)
  is the harmonic function the header wants for the mean value property.

  FINDINGS. True as stated, not vacuous (`F = exp` satisfies the hypotheses). Redundant
  hypotheses, as in wave 13: the holomorphy of `Fp` (it is the derivative of an entire
  function) and `CcontC (Fp/F)` (Rocq's integral continuity witness); `exists_log_entire`
  assumes neither. The header's "mean value property for `log F`" is not in the file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLogFExp
import TDLean.Spectral.CPrimitiveEntire

namespace TDLean.Spectral.CLogFExpEntire

open Complex Set TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CLogFExpEntire.v : logF_exp_entire.
An entire zero-free `F` with derivative `Fp` is `Cc · e^{G}` on `ℂ`, with `G' = Fp/F`. -/
theorem logF_exp_entire (F Fp : ℂ → ℂ)
    (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (HFphol : ∀ z, ∃ d, HasDerivAt Fp d z)
    (HFne0 : ∀ z, F z ≠ 0)
    (HcontG : CcontC fun w => Fp w * (F w)⁻¹) :
    ∃ (G : ℂ → ℂ) (Cc : ℂ), (∀ z, HasDerivAt G (Fp z * (F z)⁻¹) z) ∧
      ∀ z, F z = Cc * exp (G z) := by
  have Hghol : ∀ z, ∃ d, HasDerivAt (fun w => Fp w * (F w)⁻¹) d z := by
    intro z
    obtain ⟨d, hd⟩ := HFphol z
    exact ⟨_, CHoloCalculus.Cderiv_div hd (HFhol z) (HFne0 z)⟩
  obtain ⟨G, HG⟩ := CPrimitiveEntire.primitive_entire _ HcontG Hghol
  refine ⟨G, F 0 * exp (-G 0), HG, fun z => ?_⟩
  have hc := CDerivConst.Cderiv0_const_mathlib convex_univ
    (H := fun w => F w * exp (-G w))
    (fun w _ => CLogFExp.hasDerivAt_mul_exp_neg (HFhol w) (HG w) (HFne0 w))
    (mem_univ z) (mem_univ 0)
  simp only at hc
  rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- mathlib form, constant absorbed and the redundant hypotheses dropped: an entire zero-free
function is `exp ∘ G` with `G` entire. -/
theorem exists_log_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∀ z, F z ≠ 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = exp (G z) := by
  have hFd : ∀ z, HasDerivAt F (deriv F z) z := fun z => (hF z).hasDerivAt
  have hg : Continuous (fun w => deriv F w * (F w)⁻¹) :=
    ((differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)).mul
      (hF.inv hne)).continuous
  have hd2 : Differentiable ℂ (deriv F) :=
    differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)
  obtain ⟨G, Cc, hG, hFG⟩ := logF_exp_entire F (deriv F) hFd
    (fun z => ⟨_, (hd2 z).hasDerivAt⟩) hne
    (CcontC_of_continuous hg)
  have hCc : Cc ≠ 0 := by
    intro h; apply hne 0; rw [hFG 0, h, zero_mul]
  refine ⟨fun w => G w + log Cc, fun z => (hG z).differentiableAt.add_const _, fun z => ?_⟩
  rw [hFG z, Complex.exp_add, exp_log hCc, mul_comm]

/-- The consequence: `log ‖F‖ = Re G` for `F = exp ∘ G`. -/
theorem log_norm_eq_re {F G : ℂ → ℂ} (h : ∀ z, F z = exp (G z)) (z : ℂ) :
    Real.log ‖F z‖ = (G z).re := by
  rw [h, norm_exp, Real.log_exp]

/-- Non-vacuity: `exp` itself satisfies every hypothesis of `logF_exp_entire`. -/
theorem logF_exp_entire_example :
    ∃ (G : ℂ → ℂ) (Cc : ℂ), (∀ z, HasDerivAt G (exp z * (exp z)⁻¹) z) ∧
      ∀ z, exp z = Cc * exp (G z) :=
  logF_exp_entire exp exp (fun z => hasDerivAt_exp z) (fun z => ⟨_, hasDerivAt_exp z⟩)
    exp_ne_zero (CcontC_of_continuous (continuous_exp.mul (continuous_exp.inv₀ exp_ne_zero)))

end TDLean.Spectral.CLogFExpEntire
