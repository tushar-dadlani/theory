/-
  TDLean.Spectral.CRealDisk

  ORACLE: spectral-theory/CRealDisk.v

  WHAT THE ROCQ FILE PROVES. One result, `real_disk_zero`: if `F` is pointwise continuous
  and holomorphic on `{Re > 0}`, `a > 0`, and `F(s) = 0` for real `s` with `|s − a| < a/2`,
  then `F z = 0` for `|z − a| < a/7` (Rocq: clamp `G(w) = F(a + εw)`, `ε = a/7`, run its
  Cauchy tower, `CIdentityRealDom.identity_on_disk_D`). Ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`, `Cmod` the norm,
  `mkC s 0` is `(s : ℂ)`; the ε–δ continuity hypothesis is kept literally (it is unused).

  MATHLIB IDENTIFICATION. The proof is the identity theorem from a real interval,
  `CIdentityRealDom.eqOn_zero_of_eq_zero_on_real_interval` (mathlib's
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`) on the convex half-plane.

  FINDINGS. True, not vacuous, but much weaker than the truth: `real_halfplane_zero` shows
  `F` vanishes on the whole half-plane `{Re > 0}` as soon as it vanishes on any real interval
  `(a − δ, a + δ)` with `a > 0`, `δ > 0`; the radii `a/2`, `a/7` and the continuity
  hypothesis are artifacts of the clamped-tower proof.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CScaledDisk
import TDLean.Spectral.CIdentityRealDom

namespace TDLean.Spectral.CRealDisk

open Complex Set

/-- **Honest form.** A function holomorphic on `{Re > 0}` that vanishes on a real interval
`|s − a| < δ` (`a > 0`, `δ > 0`) vanishes on the whole half-plane `{Re > 0}`. -/
theorem real_halfplane_zero (F : ℂ → ℂ) (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (a δ : ℝ) (Ha : 0 < a) (Hδ : 0 < δ) (Hreal : ∀ s : ℝ, |s - a| < δ → F s = 0) :
    ∀ z, 0 < z.re → F z = 0 := by
  have hUo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := fun z hz =>
    (HFhol z hz).choose_spec.differentiableAt.differentiableWithinAt
  intro z hz
  exact CIdentityRealDom.eqOn_zero_of_eq_zero_on_real_interval hUo
    (convex_halfSpace_re_gt 0).isPreconnected hd (a0 := a) (by simpa using Ha) Hδ Hreal hz

/-- ORACLE: spectral-theory/CRealDisk.v : real_disk_zero.
`F` holomorphic on `{Re > 0}`, `F(s) = 0` for real `|s − a| < a/2` ⟹ `F = 0` on
`|z − a| < a/7` (the truth is the whole half-plane: `real_halfplane_zero`). -/
theorem real_disk_zero (F : ℂ → ℂ)
    (_HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z) (a : ℝ) (Ha : 0 < a)
    (Hreal : ∀ s : ℝ, |s - a| < a / 2 → F s = 0) :
    ∀ z : ℂ, ‖z - a‖ < a / 7 → F z = 0 := by
  intro z hz
  refine real_halfplane_zero F HFhol a (a / 2) Ha (by linarith) Hreal z ?_
  have h1 : |(z - a).re| ≤ ‖z - a‖ := abs_re_le_norm _
  rw [sub_re, ofReal_re] at h1
  linarith [neg_abs_le (z.re - a)]

end TDLean.Spectral.CRealDisk
