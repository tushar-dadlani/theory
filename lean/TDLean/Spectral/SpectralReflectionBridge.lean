/-
  TDLean.Spectral.SpectralReflectionBridge

  ORACLE: spectral-theory/SpectralReflectionBridge.v

  WHAT THE ROCQ FILE PROVES. Elementary facts about two reflections of `ℂ`, and a reformulation
  of the (unproved) Riemann Hypothesis:
  * `RiemannHypothesis` (a `def … : Prop`, restated): every zero of `XiC` has `Re z = ½`;
  * `Srefl z = 1 − z`: `Srefl_involutive`, `Re_Srefl` (`Re (1 − z) = 1 − Re z`),
    `Srefl_fixed_point` (`1 − z = z → Re z = ½`), `zeros_S_symmetric` (`XiC z = 0 →
    XiC (1 − z) = 0`, a restatement of `ZetaZeroPairing.XiC_zero_reflect`);
  * `Sbar z = 1 − z̄`: `Sbar_involutive`, `Sbar_eq_Srefl_conj`, `Sbar_fixed_iff`
    (`Sbar z = z ↔ Re z = ½`);
  * `RH_iff_no_left`, `RH_iff_no_right`: `RiemannHypothesis` holds iff every zero of `XiC`
    has `Re z ≥ ½` (resp. `Re z ≤ ½`). All 9 results and the 3 definitions are ported.

  THE RIEMANN HYPOTHESIS IS NOT PROVED, here or anywhere in the repository. `RH_iff_no_left`
  and `RH_iff_no_right` are equivalences between unproved statements, obtained in two lines
  from the symmetry `XiC z = XiC (1 − z)`; they locate no zero.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `RiemannHypothesis_iff_Xi`, `RiemannHypothesis_iff_zeta`: the restated Prop is
    `RiemannHypothesisXi.RiemannHypothesis` (definitionally) and is equivalent to
    `TDLean.Zeta.RiemannHypothesis` (neither proved).
  * `Srefl_eq_pointReflection`: `Srefl` is mathlib's point reflection through `½`
    (`AffineEquiv.pointReflection ℝ (1/2)`); `Srefl_fixed_iff`: its fixed set is `{½}`.
  * `Sbar_eq_refl`: `Sbar` is `TDLean.Zeta.refl`; `isometry_Sbar`, `isometry_Srefl`.
  * `RH_iff_zetaCont_no_left`: RH ↔ `ζ` (`TDLean.Zeta.zetaCont`) has no zero with
    `0 < Re s < ½` (uses the unconditional open-strip result).

  FINDINGS. All true, axiom-clean, none vacuous. The header's "self-adjoint involution" is
  not proved and does not apply: `Srefl` is an affine (not linear) involution, and no operator
  or inner product appears. `Srefl_fixed_point` is one direction of the exact statement
  `1 − z = z ↔ z = ½` (`Srefl_fixed_iff`). `Re_Srefl` and `Sbar_fixed_iff` involve no zeros.
  The "Hilbert–Pólya" language of the comments has no formal content here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.RiemannHypothesisXi
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

namespace TDLean.Spectral.SpectralReflectionBridge

open Complex TDLean.Spectral.RiemannXiEntire TDLean.Spectral.ZetaZeroPairing

/-- ORACLE (definition): spectral-theory/SpectralReflectionBridge.v : RiemannHypothesis.
Every zero of `XiC` lies on `Re z = ½`. A STATEMENT ONLY: not proved (RH is open). -/
def RiemannHypothesis : Prop :=
  ∀ z : ℂ, XiC z = 0 → z.re = 2⁻¹

/-- The restated Prop is `RiemannHypothesisXi.RiemannHypothesis`. Neither is proved. -/
theorem RiemannHypothesis_iff_Xi :
    RiemannHypothesis ↔ RiemannHypothesisXi.RiemannHypothesis := Iff.rfl

/-- `RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis`. Neither is proved. -/
theorem RiemannHypothesis_iff_zeta : RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis :=
  RiemannHypothesisXi.RiemannHypothesis_iff

/-! ## The reflection `S z = 1 − z` -/

/-- ORACLE (definition): spectral-theory/SpectralReflectionBridge.v : Srefl. `z ↦ 1 − z`. -/
def Srefl (z : ℂ) : ℂ := 1 - z

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Srefl_involutive. -/
theorem Srefl_involutive (z : ℂ) : Srefl (Srefl z) = z := by simp [Srefl]

/-- `Srefl` as a `Function.Involutive`. -/
theorem involutive_Srefl : Function.Involutive Srefl := Srefl_involutive

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Re_Srefl.
`Re (1 − z) = 1 − Re z` (every `z`). -/
theorem Re_Srefl (z : ℂ) : (Srefl z).re = 1 - z.re := Re_one_minus z

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Srefl_fixed_point.
`1 − z = z → Re z = ½`. (Exact form: `Srefl_fixed_iff`, the fixed set is `{½}`.) -/
theorem Srefl_fixed_point (z : ℂ) (Hfix : Srefl z = z) : z.re = 2⁻¹ :=
  reflect_fixed_point z Hfix

/-- The fixed set of `Srefl` is the single point `½`. -/
theorem Srefl_fixed_iff (z : ℂ) : Srefl z = z ↔ z = 1 / 2 := one_sub_eq_self_iff z

/-- `Srefl` is mathlib's point reflection through `½`. -/
theorem Srefl_eq_pointReflection :
    Srefl = ⇑(AffineEquiv.pointReflection ℝ ((1 : ℂ) / 2)) := by
  funext z
  rw [AffineEquiv.pointReflection_apply, Srefl, vsub_eq_sub, vadd_eq_add]
  ring

/-- `Srefl` is an isometry of `ℂ`. -/
theorem isometry_Srefl : Isometry Srefl := by
  refine Isometry.of_dist_eq fun z w => ?_
  simp only [Srefl, dist_eq_norm]
  rw [show 1 - z - (1 - w) = -(z - w) by ring, norm_neg]

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : zeros_S_symmetric.
`XiC z = 0 → XiC (1 − z) = 0` (`ZetaZeroPairing.XiC_zero_reflect`). -/
theorem zeros_S_symmetric (z : ℂ) (Hz : XiC z = 0) : XiC (Srefl z) = 0 :=
  XiC_zero_reflect z Hz

/-! ## The reflection `Sbar z = 1 − z̄` across the critical line -/

/-- ORACLE (definition): spectral-theory/SpectralReflectionBridge.v : Sbar. `z ↦ 1 − z̄`. -/
def Sbar (z : ℂ) : ℂ := 1 - (starRingEnd ℂ) z

/-- `Sbar` is the repository's `TDLean.Zeta.refl`. -/
theorem Sbar_eq_refl : Sbar = TDLean.Zeta.refl := rfl

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Sbar_involutive. -/
theorem Sbar_involutive (z : ℂ) : Sbar (Sbar z) = z := TDLean.Zeta.refl_involutive z

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Sbar_eq_Srefl_conj. -/
theorem Sbar_eq_Srefl_conj (z : ℂ) : Sbar z = Srefl ((starRingEnd ℂ) z) := rfl

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : Sbar_fixed_iff.
`1 − z̄ = z ↔ Re z = ½` (every `z`; no zeros involved). -/
theorem Sbar_fixed_iff (z : ℂ) : Sbar z = z ↔ z.re = 2⁻¹ := by
  rw [Sbar_eq_refl, TDLean.Zeta.refl_fixed_iff]; norm_num

/-- `Sbar` is an isometry of `ℂ` (the reflection across `Re z = ½`). -/
theorem isometry_Sbar : Isometry Sbar := by
  refine Isometry.of_dist_eq fun z w => ?_
  simp only [Sbar, dist_eq_norm]
  rw [show 1 - (starRingEnd ℂ) z - (1 - (starRingEnd ℂ) w) = -(starRingEnd ℂ) (z - w) by
    simp only [map_sub]; ring, norm_neg, Complex.norm_conj]

/-- The zero set of `XiC` is `Sbar`-invariant (`ZetaZeroPairing.XiC_zero_refl`). -/
theorem zeros_Sbar_symmetric (z : ℂ) (Hz : XiC z = 0) : XiC (Sbar z) = 0 :=
  XiC_zero_refl Hz

/-! ## One-sided reformulations of the (unproved) `RiemannHypothesis` -/

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : RH_iff_no_left.
`RiemannHypothesis ↔` every zero of `XiC` has `½ ≤ Re z`. Equivalence of unproved Props. -/
theorem RH_iff_no_left : RiemannHypothesis ↔ ∀ z, XiC z = 0 → 2⁻¹ ≤ z.re := by
  constructor
  · intro RH z Hz; rw [RH z Hz]
  · intro Hleft z Hz
    have h1 := Hleft z Hz
    have h2 := Hleft (Srefl z) (zeros_S_symmetric z Hz)
    rw [Re_Srefl] at h2
    norm_num at h1 h2 ⊢
    linarith

/-- ORACLE: spectral-theory/SpectralReflectionBridge.v : RH_iff_no_right.
`RiemannHypothesis ↔` every zero of `XiC` has `Re z ≤ ½`. Equivalence of unproved Props. -/
theorem RH_iff_no_right : RiemannHypothesis ↔ ∀ z, XiC z = 0 → z.re ≤ 2⁻¹ := by
  constructor
  · intro RH z Hz; rw [RH z Hz]
  · intro Hright z Hz
    have h1 := Hright z Hz
    have h2 := Hright (Srefl z) (zeros_S_symmetric z Hz)
    rw [Re_Srefl] at h2
    norm_num at h1 h2 ⊢
    linarith

/-- `RiemannHypothesis ↔ ζ` (`TDLean.Zeta.zetaCont`) has no zero with `0 < Re s < ½`.
An equivalence of unproved Props; it uses the unconditional open-strip result. -/
theorem RH_iff_zetaCont_no_left :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 2⁻¹ → TDLean.Zeta.zetaCont s ≠ 0 := by
  rw [RH_iff_no_left]
  constructor
  · intro H s h0 h1 hz
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
    have := H s ((RiemannHypothesisXi.XiC_eq_zero_iff_zetaCont h0 hs1).2 hz)
    linarith
  · intro H z hz
    by_contra hlt
    have hs := RiemannHypothesisXi.XiC_zeros_in_open_strip hz
    exact H z hs.1 (not_le.1 hlt) ((RiemannHypothesisXi.XiC_eq_zero_iff_zetaCont hs.1
      (RiemannHypothesisXi.ne_one_of_XiC_eq_zero hz)).1 hz)

end TDLean.Spectral.SpectralReflectionBridge
