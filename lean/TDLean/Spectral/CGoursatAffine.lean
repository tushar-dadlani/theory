/-
  TDLean.Spectral.CGoursatAffine

  ORACLE: spectral-theory/CGoursatAffine.v

  WHAT IS PROVED. All three Rocq results. For constants `c0 c1 zc : ℂ`, the affine function
  `Aff z = c0 + c1 (z − zc)` has the primitive `AffH z = c0 z + c1 · ½ (z − zc)²`
  (`AffH_deriv`), is continuous along every path (`Ccont_Aff`, Rocq `CcontC`), and its
  triangle boundary integral vanishes for every triangle (`affine_tri_zero`), by
  `CGoursatFTC.tri_int_primitive_zero`.

  MATHLIB IDENTIFICATIONS. `is_Cderiv` is `HasDerivAt` (DICTIONARY); `tri_int` is
  `CTriangle.tri_int`, a sum of three mathlib interval integrals. `affine_tri_zero` is also
  the instance `f = Aff` of Goursat for entire functions
  (`CGoursatFTC.tri_int_eq_zero_of_differentiable`; `affine_tri_zero_of_differentiable`).

  FINDINGS. True as stated, none vacuous. The Rocq signature of `affine_tri_zero` carries the
  continuity witness `Ccont_Aff`; the Lean `tri_int` needs no witness. Axioms: the standard
  three.
-/
import TDLean.Spectral.CGoursatFTC

namespace TDLean.Spectral.CGoursatAffine

open TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle TDLean.Spectral.CGoursatFTC

section Affine

variable (c0 c1 zc : ℂ)

/-- ORACLE: spectral-theory/CGoursatAffine.v : Aff. The affine approximant. -/
def Aff (z : ℂ) : ℂ := c0 + c1 * (z - zc)

/-- ORACLE: spectral-theory/CGoursatAffine.v : AffH. Its explicit primitive. -/
noncomputable def AffH (z : ℂ) : ℂ := c0 * z + c1 * (((2⁻¹ : ℝ) : ℂ) * ((z - zc) * (z - zc)))

/-- ORACLE: spectral-theory/CGoursatAffine.v : AffH_deriv. -/
theorem AffH_deriv (z : ℂ) : HasDerivAt (AffH c0 c1 zc) (Aff c0 c1 zc z) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - zc) 1 z := (hasDerivAt_id z).sub_const zc
  have h2 := ((h1.mul h1).const_mul (((2⁻¹ : ℝ) : ℂ))).const_mul c1
  have h3 := ((hasDerivAt_id z).const_mul c0).add h2
  convert h3 using 1
  simp only [Aff]; push_cast; ring

/-- ORACLE: spectral-theory/CGoursatAffine.v : Ccont_Aff. -/
theorem Ccont_Aff : CcontC (Aff c0 c1 zc) :=
  CcontC_of_continuous (by unfold Aff; fun_prop)

/-- ORACLE: spectral-theory/CGoursatAffine.v : affine_tri_zero.
The affine part integrates to `0` over every triangle. -/
theorem affine_tri_zero (v0 v1 v2 : ℂ) : tri_int (Aff c0 c1 zc) v0 v1 v2 = 0 :=
  tri_int_primitive_zero (AffH c0 c1 zc) (Aff c0 c1 zc) v0 v1 v2 (AffH_deriv c0 c1 zc)

/-- The same through Goursat for entire functions (`Aff` is a polynomial). -/
theorem affine_tri_zero_of_differentiable (v0 v1 v2 : ℂ) :
    tri_int (Aff c0 c1 zc) v0 v1 v2 = 0 :=
  tri_int_eq_zero_of_differentiable (by unfold Aff; fun_prop) v0 v1 v2

end Affine

end TDLean.Spectral.CGoursatAffine
