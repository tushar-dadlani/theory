/-
  TDLean.Spectral.CHoloCcontC

  ORACLE: spectral-theory/CHoloCcontC.v

  What the Rocq file proves. A function with a complex derivative at every point is
  path-continuous in the Rocq sense (`holo_CcontC : (∀ z, ∃ d, is_Cderiv F z d) → CcontC F`:
  `F ∘ g` is continuous for every continuous path `g : ℝ → ℂ`), via the inequality
  `|z| ≤ |Re z| + |Im z|` (`Cmod_le_ReIm`); and the two-point ε–δ form of pointwise continuity
  (`holo_ptcont`).

  mathlib identifications. `is_Cderiv` is `HasDerivAt`; `∀ z, ∃ d, HasDerivAt F d z` is
  `Differentiable ℂ F` (`forall_hasDerivAt_iff_differentiable`), which gives `Continuous F`
  (`Differentiable.continuous`, pointwise `HasDerivAt.continuousAt`); `CcontC` then follows
  from the repository bridge `CSegInt.CcontC_of_continuous`. `Cmod_le_ReIm` is mathlib's
  `Complex.norm_le_abs_re_add_abs_im`; `holo_ptcont` is `Metric.continuousAt_iff`.

  Findings. All true as stated. `holo_ptcont` needs only the derivative at the point `z`
  itself (`ptcont_of_hasDerivAt`). The Rocq header's application (feeding `Log F` into the
  mean value property) is not in the file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CSegInt

namespace TDLean.Spectral.CHoloCcontC

open TDLean.Spectral.CIntegral2 TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CHoloCcontC.v : Cmod_le_ReIm. -/
theorem Cmod_le_ReIm (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c

/-- The Rocq hypothesis "a derivative at every point" is mathlib's `Differentiable ℂ F`. -/
theorem forall_hasDerivAt_iff_differentiable (F : ℂ → ℂ) :
    (∀ z, ∃ d, HasDerivAt F d z) ↔ Differentiable ℂ F :=
  ⟨fun h z => (h z).choose_spec.differentiableAt, fun h z => ⟨_, (h z).hasDerivAt⟩⟩

/-- Pointwise holomorphy everywhere gives (mathlib) continuity. -/
theorem continuous_of_forall_hasDerivAt {F : ℂ → ℂ} (h : ∀ z, ∃ d, HasDerivAt F d z) :
    Continuous F :=
  ((forall_hasDerivAt_iff_differentiable F).1 h).continuous

/-- ORACLE: spectral-theory/CHoloCcontC.v : holo_CcontC. -/
theorem holo_CcontC (F : ℂ → ℂ) (h : ∀ z, ∃ d, HasDerivAt F d z) : CcontC F :=
  CcontC_of_continuous (continuous_of_forall_hasDerivAt h)

/-- The two-point ε–δ continuity at `z`, from the derivative at `z` alone. -/
theorem ptcont_of_hasDerivAt {F : ℂ → ℂ} {z d : ℂ} (hd : HasDerivAt F d z) (eps : ℝ)
    (heps : 0 < eps) : ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps := by
  obtain ⟨del, hdel, H⟩ := Metric.continuousAt_iff.1 hd.continuousAt eps heps
  exact ⟨del, hdel, fun z' hz' => by simpa [dist_eq_norm] using H (by simpa [dist_eq_norm])⟩

/-- ORACLE: spectral-theory/CHoloCcontC.v : holo_ptcont. -/
theorem holo_ptcont (F : ℂ → ℂ) (h : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) (eps : ℝ)
    (heps : 0 < eps) : ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps :=
  ptcont_of_hasDerivAt (h z).choose_spec eps heps

end TDLean.Spectral.CHoloCcontC
