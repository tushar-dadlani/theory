/-
  TDLean.Spectral.ZetaFunctionalEq

  ORACLE: spectral-theory/ZetaFunctionalEq.v

  WHAT THE ROCQ FILE PROVES. With `LambdaC z := 2 · XiC z · (z(z − 1))⁻¹` (`XiC` the entire
  `RiemannXiEntire.XiC`): `LambdaC z = LambdaC (1 − z)` for every `z` (`LambdaC_FE`, from
  `XiC_symmetric` and `(1 − z)((1 − z) − 1) = z(z − 1)`); for real `s > 1`,
  `LambdaC s = π^{−s/2} Γ(s/2) ζ(s)` (`LambdaC_agree`, `Γ = GammaReal.Gam`,
  `ζ = Ell2ZetaCont.zeta_cont`) and `= π^{−s/2} Γ(s/2) · zetaC s`
  (`LambdaC_is_completion_of_zetaC`).
  All 3 Rocq results and the definition `LambdaC` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `LambdaC_eq_completedZeta`: off `{0, 1}`, `LambdaC = TDLean.FE.completedZeta` (`Λ`), so
    `LambdaC_FE` there is `TDLean.FE.completedZeta_symm`; `LambdaC_zero_one`: at the two poles
    of `Λ`, `LambdaC` is `0` (Lean's and Rocq's `0⁻¹ = 0`).
  * `LambdaC_agree_all`: the real identity for every real `s > 0`, `s ≠ 1`, not only `s > 1`.
  * `LambdaC_eq_Gamma_zetaCont`: with mathlib's `Complex.Gamma` and the repository's
    continued `ζ` (`TDLean.Zeta.zetaCont`), `LambdaC s = π^{−s/2} Γ(s/2) ζ(s)` on `Re s > 0`.

  FINDINGS. All true as stated. `LambdaC_FE` is the functional equation of `Λ` only off the
  poles; at `z ∈ {0, 1}` it reads `0 = 0` by the division convention. The equation itself
  is inherited from `XiC_symmetric` (algebra on the theta-tail formula), as the header says.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaXiLink
import TDLean.Spectral.GammaReal
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.CZeta
import TDLean.Spectral.XiReflection

namespace TDLean.Spectral.ZetaFunctionalEq

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC XiC_symmetric)
open TDLean.Spectral.GammaReal (Gam)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE (definition): spectral-theory/ZetaFunctionalEq.v : LambdaC.
`2 · XiC z · (z(z − 1))⁻¹`. -/
noncomputable def LambdaC (z : ℂ) : ℂ := ((2 : ℝ) : ℂ) * (XiC z * (z * (z - 1))⁻¹)

/-- ORACLE: spectral-theory/ZetaFunctionalEq.v : LambdaC_FE.
`LambdaC z = LambdaC (1 − z)` for every `z`. -/
theorem LambdaC_FE (z : ℂ) : LambdaC z = LambdaC (1 - z) := by
  rw [LambdaC, LambdaC, ← XiC_symmetric, show (1 - z) * (1 - z - 1) = z * (z - 1) by ring]

/-- ORACLE: spectral-theory/ZetaFunctionalEq.v : LambdaC_agree.
`LambdaC s = π^{−s/2} Γ(s/2) ζ(s)` for real `s > 1`. -/
theorem LambdaC_agree (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2) (Hs : 1 < s) :
    LambdaC (s : ℂ) = ((Real.pi ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s : ℝ) : ℂ) := by
  rw [LambdaC, ZetaXiLink.XiC_is_completed_zeta s Hs0 Hs1 Hs2 Hs]
  have h0 : (s : ℂ) ≠ 0 := by exact_mod_cast Hs0.ne'
  have h1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Hs1)
  push_cast
  field_simp

/-- ORACLE: spectral-theory/ZetaFunctionalEq.v : LambdaC_is_completion_of_zetaC.
`LambdaC s = (π^{−s/2} Γ(s/2)) · zetaC s` for real `s > 1`. -/
theorem LambdaC_is_completion_of_zetaC (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2)
    (H0 : 0 < (s : ℂ).re) (H1 : 1 - (s : ℂ) ≠ 0) (Hs : 1 < s) :
    LambdaC (s : ℂ) =
      ((Real.pi ^ (-(s / 2)) * Gam (s / 2) : ℝ) : ℂ) * CZeta.zetaC (s : ℂ) H0 H1 := by
  rw [LambdaC_agree s Hs0 Hs1 Hs2 Hs, CZeta.zetaC_agree s Hs0 Hs1 H0 H1]
  push_cast; ring

/-! ## Beyond Rocq -/

/-- **`LambdaC` is the completed zeta** `Λ = TDLean.FE.completedZeta` off `{0, 1}`. -/
theorem LambdaC_eq_completedZeta {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    LambdaC z = TDLean.FE.completedZeta z := by
  rw [LambdaC, RiemannXiEntire.XiC_eq_completedZeta h0 h1]
  have h1' : z - 1 ≠ 0 := sub_ne_zero.2 h1
  push_cast
  field_simp

/-- At the poles `0, 1` of `Λ`, `LambdaC` is `0` (division by zero). -/
theorem LambdaC_zero_one : LambdaC 0 = 0 ∧ LambdaC 1 = 0 := by
  constructor <;> simp [LambdaC]

/-- `LambdaC_FE` off the poles is the functional equation of `Λ`
(`TDLean.FE.completedZeta_symm`). -/
theorem completedZeta_FE_of_LambdaC {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    TDLean.FE.completedZeta z = TDLean.FE.completedZeta (1 - z) := by
  have h0' : 1 - z ≠ 0 := fun h => h1 (by linear_combination -h)
  have h1' : 1 - z ≠ 1 := fun h => h0 (by linear_combination -h)
  rw [← LambdaC_eq_completedZeta h0 h1, ← LambdaC_eq_completedZeta h0' h1', LambdaC_FE]

/-- `LambdaC_agree` for every real `s > 0`, `s ≠ 1` (`ζ = zeta_cont`, the continuation). -/
theorem LambdaC_agree_all (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    LambdaC (s : ℂ) = ((Real.pi ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s : ℝ) : ℂ) := by
  rw [LambdaC_eq_completedZeta (by exact_mod_cast Hs0.ne') (by exact_mod_cast Hs1),
    XiReflection.Xi_completed_all s Hs0 Hs1, XiReflection.Xi_eq_completedZeta]

/-- With mathlib's `Γ` and the repository's continued `ζ`: on `Re s > 0`, `s ≠ 1`,
`LambdaC s = π^{−s/2} Γ(s/2) ζ(s)`. -/
theorem LambdaC_eq_Gamma_zetaCont {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    LambdaC s = ((Real.pi : ℝ) : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
      TDLean.Zeta.zetaCont s := by
  have h0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  rw [LambdaC_eq_completedZeta h0 h1, TDLean.FE.completedZeta_eq_zetaCont hs h1]

end TDLean.Spectral.ZetaFunctionalEq
