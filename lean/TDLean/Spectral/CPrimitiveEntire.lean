/-
  TDLean.Spectral.CPrimitiveEntire

  ORACLE: spectral-theory/CPrimitiveEntire.v

  WHAT IS PROVED. An entire function has an entire primitive (`primitive_entire`): for `g` with a
  complex derivative everywhere (and `CcontC g`), the single segment-integral function
  `PrimE g 0 = (z ↦ ∫_{[0, z]} g)` of `CGoursatExcept` has derivative `g z` at every `z`, by
  applying the disc result (`CGoursatExcept.PrimE_deriv`) on the disc of radius `|z| + 1`. The
  one Rocq result is ported, following that route.

  MATHLIB IDENTIFICATIONS. `∀ z, ∃ d, is_Cderiv g z d` is `Differentiable ℂ g`
  (`CHoloCcontC.forall_hasDerivAt_iff_differentiable`), "has a primitive on ℂ" is
  `Complex.IsExactOn g univ`, and the theorem is mathlib's `Differentiable.isExactOn_univ`
  (Morera's route; `primitive_entire_mathlib`). The primitive is
  `TDLean.Newman.chordIntegral g 0` (`PrimE_eq_chordIntegral`) and coincides with wave 9's
  `CPrimitive.Prim g 0` (`PrimE_eq_Prim`).

  FINDINGS. True as stated, not vacuous. It duplicates wave 9: `CPrimitive.Prim_deriv` /
  `isExactOn_univ_Prim` already prove that `Prim g z0 = PrimE g z0` is a primitive of an entire
  `g` (through Goursat for entire functions rather than through the disc). The hypothesis
  `CcontC g` is redundant (an entire function is continuous, `CHoloCcontC.holo_CcontC`):
  `primitive_entire_holo`. The header's applications (mean value property for `log F`) are not
  in the file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimitiveDisk
import TDLean.Spectral.CPrimitive
import TDLean.Spectral.CHoloCcontC

namespace TDLean.Spectral.CPrimitiveEntire

open Complex Set TDLean.Spectral.CSegInt TDLean.Spectral.CGoursatExcept
  TDLean.Spectral.CPrimitiveDisk

/-- ORACLE: spectral-theory/CPrimitiveEntire.v : primitive_entire.
An entire `g` has an entire primitive, namely `PrimE g 0 = (z ↦ ∫_{[0, z]} g)`. -/
theorem primitive_entire (g : ℂ → ℂ) (Hg : CcontC g) (Hghol : ∀ z, ∃ d, HasDerivAt g d z) :
    ∃ G : ℂ → ℂ, ∀ z, HasDerivAt G (g z) z := by
  refine ⟨PrimE g 0, fun z => ?_⟩
  have hR : (0 : ℝ) < ‖z‖ + 1 := by positivity
  have hz : disk (‖z‖ + 1) z := by simp [disk]
  have h0 : disk (‖z‖ + 1) 0 := by simpa [disk] using hR
  have hbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - 0‖ < eta → ‖g w‖ ≤ M := by
    obtain ⟨d0, hd0⟩ := Hghol 0
    obtain ⟨eta, heta, Hb⟩ := Cderiv_cont_w g 0 d0 hd0 1 one_pos
    refine ⟨‖g 0‖ + 1, eta, heta, fun w hw => ?_⟩
    have := Hb w hw
    linarith [norm_le_insert' (g w) (g 0)]
  exact PrimE_deriv (disk_convex _) (disk_open _) Hg h0 (fun z' _ _ => Hghol z') hbd
    (fun z' _ => (Hghol z').choose_spec.continuousAt) h0 z hz

/-- The primitive is `TDLean.Newman.chordIntegral g 0`. -/
theorem PrimE_eq_chordIntegral' (g : ℂ → ℂ) (Hg : CcontC g) (z : ℂ) :
    PrimE g 0 z = TDLean.Newman.chordIntegral g 0 z :=
  PrimE_eq_chordIntegral g 0 Hg z

/-- The primitive is wave 9's `CPrimitive.Prim g 0` (both are `seg_int g 0`). -/
theorem PrimE_eq_Prim (g : ℂ → ℂ) (z0 z : ℂ) : PrimE g z0 z = CPrimitive.Prim g z0 z := rfl

/-- mathlib's form: an entire function is exact on `ℂ` (`Differentiable.isExactOn_univ`). -/
theorem primitive_entire_mathlib {g : ℂ → ℂ} (hg : Differentiable ℂ g) : IsExactOn g univ :=
  hg.isExactOn_univ

/-- Finding: `primitive_entire` without the redundant `CcontC g`. -/
theorem primitive_entire_holo (g : ℂ → ℂ) (Hghol : ∀ z, ∃ d, HasDerivAt g d z) :
    ∃ G : ℂ → ℂ, ∀ z, HasDerivAt G (g z) z :=
  primitive_entire g (CHoloCcontC.holo_CcontC g Hghol) Hghol

end TDLean.Spectral.CPrimitiveEntire
