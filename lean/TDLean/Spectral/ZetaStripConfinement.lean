/-
  TDLean.Spectral.ZetaStripConfinement

  ORACLE: spectral-theory/ZetaStripConfinement.v

  WHAT THE ROCQ FILE PROVES (unconditionally, despite the "reduction" title).
  * `GammaC_half_ne0`: `GammaC (w/2) ≠ 0` for `Re w > 1` (from `GammaCNe0.GammaC_ne0_final`);
  * `LambdaC_completion_complex`: `LambdaC w = π^{−w/2} · GammaC(w/2) · ζ(w)` for `Re w > 1`,
    algebra over `CZetaXiComplex.XiC_completed_complex`;
  * `XiC_nonzero_gt1`: `XiC w ≠ 0` for `Re w > 1` (Euler product, `zetaC_nonzero`);
  * `XiC_zeros_in_strip`: every zero of `XiC` has `0 ≤ Re z ≤ 1` (fold by `XiC_symmetric`);
  * helpers `Cpw_ne0`, `half_eq`, `mhalf_eq`, `Re_Cminus_C1`.
  All 8 Rocq results are ported with their names.

  TRANSCRIPTION. `Cpw` is `CexpFull.Cpw` (`= cpow` for a positive base, `Cpw_eq_cpow`);
  `RtoC (/ 2)` is `((2⁻¹ : ℝ) : ℂ)`; `zetaC` is `CZeta.zetaC` (`= TDLean.Zeta.zetaCont`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `LambdaC_completion_strip`: `LambdaC w = π^{−w/2} Γ(w/2) ζ(w)` with mathlib's `cpow`,
    `Complex.Gamma` and `TDLean.Zeta.zetaCont`, on all of `Re w > 0`, `w ≠ 1` (not only
    `Re w > 1`), from `CZetaStripId.XiC_completed_strip`.
  * `XiC_zeros_in_strip` is `RiemannXiEntire.XiC_zeros_in_strip`; the strictly stronger
    open-strip statement is `RiemannHypothesisXi.XiC_zeros_in_open_strip` (`ZetaOpenStrip`).

  FINDINGS. All true, none vacuous. The header's "conditional form"/"reduction" is stale: both
  former hypotheses are theorems. `Re_Cminus_C1`, `half_eq`, `mhalf_eq` are ring identities.
  The strip is closed; nothing about the critical line (RH is open, not proved here).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaStripId
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.ZetaFunctionalEq

namespace TDLean.Spectral.ZetaStripConfinement

open Complex
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.RiemannXiEntire (XiC XiC_symmetric)
open TDLean.Spectral.CZetaXiComplex (halfz mhalfz archexp prefac RHSz)
open TDLean.Spectral.ZetaFunctionalEq (LambdaC)
open TDLean.Spectral.CZeta (zetaC)

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : Cpw_ne0. `Cpw c w ≠ 0`. -/
theorem Cpw_ne0 (c : ℝ) (w : ℂ) : Cpw c w ≠ 0 := by
  rw [Cpw, CexpFull.Cexpf_eq]; exact CexpFull.Cexpf_ne0 _

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : half_eq. `w · ½ = halfz w`. -/
theorem half_eq (w : ℂ) : w * ((2⁻¹ : ℝ) : ℂ) = halfz w := by
  unfold halfz; ring

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : mhalf_eq. `−(w · ½) = mhalfz w`. -/
theorem mhalf_eq (w : ℂ) : -(w * ((2⁻¹ : ℝ) : ℂ)) = mhalfz w := by
  unfold mhalfz; push_cast; ring

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : GammaC_half_ne0.
`GammaC (w/2) ≠ 0` for `Re w > 1`. -/
theorem GammaC_half_ne0 (w : ℂ) (Hw : 1 < w.re) : GammaC (w * ((2⁻¹ : ℝ) : ℂ)) ≠ 0 := by
  apply GammaCNe0.GammaC_ne0_final
  simp; linarith

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : LambdaC_completion_complex.
`LambdaC w = π^{−w/2} · GammaC(w/2) · ζ(w)` for `Re w > 1` (`Cpw π`, `zetaC`). -/
theorem LambdaC_completion_complex (w : ℂ) (Hw0 : 0 < w.re) (Hw1 : 1 - w ≠ 0)
    (Hw : 1 < w.re) :
    LambdaC w = Cpw Real.pi (-(w * ((2⁻¹ : ℝ) : ℂ)))
      * (GammaC (w * ((2⁻¹ : ℝ) : ℂ)) * zetaC w Hw0 Hw1) := by
  rw [mhalf_eq, half_eq, ← ZetaFn.zF_eq w Hw0 Hw1]
  have hw0 : w ≠ 0 := by rintro rfl; simp at Hw0
  have hw1 : w - 1 ≠ 0 := fun h => Hw1 (by rw [← neg_sub, h, neg_zero])
  rw [LambdaC, CZetaXiComplex.XiC_completed_complex w Hw, RHSz, prefac, archexp]
  field_simp
  push_cast
  ring

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : Re_Cminus_C1. `Re (1 − w) = 1 − Re w`. -/
theorem Re_Cminus_C1 (w : ℂ) : (1 - w).re = 1 - w.re := by simp

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : XiC_nonzero_gt1.
`XiC w ≠ 0` for `Re w > 1`. -/
theorem XiC_nonzero_gt1 (w : ℂ) (Hw : 1 < w.re) : XiC w ≠ 0 := by
  have Hw0 : 0 < w.re := by linarith
  have Hw1 : 1 - w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have HL : LambdaC w ≠ 0 := by
    rw [LambdaC_completion_complex w Hw0 Hw1 Hw]
    exact mul_ne_zero (Cpw_ne0 _ _)
      (mul_ne_zero (GammaC_half_ne0 w Hw) (CEulerProductZeta.zetaC_nonzero w Hw Hw0 Hw1))
  intro HX
  exact HL (by rw [LambdaC, HX]; ring)

/-- ORACLE: spectral-theory/ZetaStripConfinement.v : XiC_zeros_in_strip.
Every zero of `XiC` lies in the closed strip `0 ≤ Re z ≤ 1` (unconditional). -/
theorem XiC_zeros_in_strip (z : ℂ) (Hz : XiC z = 0) : 0 ≤ z.re ∧ z.re ≤ 1 := by
  refine ⟨?_, ?_⟩
  · by_contra H
    have Hgt : 1 < (1 - z).re := by rw [Re_Cminus_C1]; linarith
    exact XiC_nonzero_gt1 (1 - z) Hgt (by rw [← XiC_symmetric]; exact Hz)
  · by_contra H
    exact XiC_nonzero_gt1 z (not_le.1 H) Hz

/-! ## Beyond Rocq -/

/-- The same statement as `RiemannXiEntire.XiC_zeros_in_strip`. -/
theorem XiC_zeros_in_strip_eq (z : ℂ) (Hz : XiC z = 0) :
    XiC_zeros_in_strip z Hz = RiemannXiEntire.XiC_zeros_in_strip Hz := rfl

/-- **The completion identity on the whole strip** with mathlib's objects:
`LambdaC w = π^{−w/2} Γ(w/2) ζ(w)` for `Re w > 0`, `w ≠ 1` (`ζ = TDLean.Zeta.zetaCont`). -/
theorem LambdaC_completion_strip (w : ℂ) (Hw0 : 0 < w.re) (Hw1 : w ≠ 1) :
    LambdaC w = ((Real.pi : ℝ) : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)
      * TDLean.Zeta.zetaCont w := by
  have H1 : 1 - w ≠ 0 := fun h => Hw1 (sub_eq_zero.1 h).symm
  have hw0 : w ≠ 0 := by rintro rfl; simp at Hw0
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 Hw1
  have hre : 0 < (halfz w).re := by rw [CZetaXiComplex.halfz_eq]; simp; linarith
  rw [LambdaC, CZetaStripId.XiC_completed_strip w Hw0, CZetaStripId.RHSc,
    CZetaRegular6.BfnT_eq w Hw0 H1, ZetaFn.zF_eq_zetaCont ⟨Hw0, H1⟩,
    CZetaXiComplex.archexp_eq, GammaC_eq_Gamma _ hre, CZetaXiComplex.halfz_eq]
  field_simp
  push_cast
  ring

/-- `LambdaC_completion_complex` in mathlib form (`Re w > 1`). -/
theorem LambdaC_completion_cpow (w : ℂ) (Hw : 1 < w.re) :
    LambdaC w = ((Real.pi : ℝ) : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)
      * TDLean.Zeta.zetaCont w :=
  LambdaC_completion_strip w (by linarith) (by rintro rfl; simp at Hw)

end TDLean.Spectral.ZetaStripConfinement
