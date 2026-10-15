/-
  TDLean.Spectral.CZetaStripId

  ORACLE: spectral-theory/CZetaStripId.v

  WHAT THE ROCQ FILE PROVES. With `RHSc z = ½ z · π^{−z/2} GammaC(z/2) · BfnT z`, where
  `BfnT z` is the regular factor `(z − 1)ζ(z)` (filled in at `z = 1`, `CZetaRegular6.BfnT`):
  * `XiC_completed_strip`: `XiC z = RHSc z` on all of `Re z > 0`, **including `z = 1`**; by the
    identity theorem `CZetaMarchH.region_reach` applied to `Dc = XiC − RHSc`, holomorphic on
    `Re z > 0` (`RHSc_holo`, `Dc_holo`, `Dc_ptc`) and zero on `Re z > 1` (`Dc_vanish1`, from
    `CZetaXiComplex.XiC_completed_complex`);
  * `zetaC_zero_implies_XiC_zero`: `ζ(z) = 0 ⇒ XiC z = 0` on `Re z > 0`, `z ≠ 1`;
  * `XiC_zero_iff_zetaC_zero`: the converse too, under `Re z < 1` and `GammaC(z/2) ≠ 0`;
    helper `Cmul_eq0_l`. All 8 Rocq results and the definitions `RHSc`, `Dc` are ported.

  TRANSCRIPTION. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `Cminus C1 z ≠ C0` is
  `1 − z ≠ 0`, `zetaC` is `CZeta.zetaC` (`= TDLean.Zeta.zetaCont`, `CZeta.zetaC_eq_zetaCont`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `xi_eq_Breg_strip`: `TDLean.FE.xi z = z/2 · π^{−z/2} Γ(z/2) · Breg z` on `Re z > 0` with
    mathlib's `cpow`, `Complex.Gamma` and `CZetaRegular.Breg` (`= (z − 1)ζ(z)` off `1`).
  * `GammaC_halfz_ne_zero`: the hypothesis `GammaC(z/2) ≠ 0` always holds on `Re z > 0`
    (`Complex.Gamma_ne_zero_of_re_pos`).
  * `xi_eq_zero_iff_zetaCont_eq_zero`: `ξ(z) = 0 ↔ ζ(z) = 0` on `{Re z > 0} \ {1}`, without
    the hypotheses `Re z < 1` and `GammaC(z/2) ≠ 0`.

  FINDINGS. All true, none vacuous. In `XiC_zero_iff_zetaC_zero` both extra hypotheses are
  redundant: `GammaC(z/2) ≠ 0` always holds there, and `Re z < 1` is never used (`z ≠ 1` is
  `H1`). Neither side is shown to have a zero; nothing about the location of zeros of ζ.
  `Dc_ptc` is a consequence of `Dc_holo` (continuity of a differentiable function).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaXiComplex
import TDLean.Spectral.CZetaRegular6
import TDLean.Spectral.CZetaMarchH

namespace TDLean.Spectral.CZetaStripId

open Complex
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CZetaXiComplex (halfz archexp prefac RHSz)
open TDLean.Spectral.CZetaRegular6 (BfnT)
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.CZeta (zetaC)

/-- ORACLE (definition): spectral-theory/CZetaStripId.v : RHSc.
The regular completed right-hand side `½ z · π^{−z/2} GammaC(z/2) · BfnT z`. -/
noncomputable def RHSc (z : ℂ) : ℂ :=
  ((2⁻¹ : ℝ) : ℂ) * z * (archexp z * GammaC (halfz z)) * BfnT z

/-- ORACLE (definition): spectral-theory/CZetaStripId.v : Dc. `XiC − RHSc`. -/
noncomputable def Dc (z : ℂ) : ℂ := XiC z - RHSc z

/-- ORACLE: spectral-theory/CZetaStripId.v : RHSc_holo. Holomorphic on `Re z > 0`. -/
theorem RHSc_holo (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt RHSc d z := by
  obtain ⟨d2, H2⟩ := CZetaXiComplex.archexp_holo z
  obtain ⟨d3, H3⟩ := CZetaXiComplex.gammahalf_holo z Hz
  obtain ⟨d4, H4⟩ := CZetaRegular6.BfnT_holo z Hz
  exact ⟨_, (((hasDerivAt_id z).const_mul ((2⁻¹ : ℝ) : ℂ)).mul (H2.mul H3)).mul H4⟩

/-- ORACLE: spectral-theory/CZetaStripId.v : Dc_holo. Holomorphic on `Re z > 0`. -/
theorem Dc_holo (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt Dc d z := by
  obtain ⟨dr, Hr⟩ := RHSc_holo z Hz
  exact ⟨_, (RiemannXiEntire.differentiable_XiC z).hasDerivAt.sub Hr⟩

/-- ORACLE: spectral-theory/CZetaStripId.v : Dc_ptc. `Dc` is continuous on `Re z > 0`. -/
theorem Dc_ptc (z : ℂ) (Hz : 0 < z.re) (e : ℝ) (He : 0 < e) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖Dc z' - Dc z‖ < e := by
  obtain ⟨d, Hd⟩ := Dc_holo z Hz
  obtain ⟨del, Hdel, Hc⟩ := CHoloCalculus.is_Cderiv_cont Hd e He
  refine ⟨del, Hdel, fun z' Hz' => ?_⟩
  have := Hc (z' - z) Hz'
  rwa [add_sub_cancel] at this

/-- ORACLE: spectral-theory/CZetaStripId.v : Dc_vanish1. `Dc = 0` on `Re z > 1`. -/
theorem Dc_vanish1 (z : ℂ) (Hz : 1 < z.re) : Dc z = 0 := by
  have H0 : 0 < z.re := by linarith
  have Hne : 1 - z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [Dc, CZetaXiComplex.XiC_completed_complex z Hz, RHSz, RHSc, prefac,
    CZetaRegular6.BfnT_eq z H0 Hne]
  ring

/-- ORACLE: spectral-theory/CZetaStripId.v : XiC_completed_strip.
**The strip identity** `XiC z = ½ z π^{−z/2} GammaC(z/2) BfnT z` on all of `Re z > 0`. -/
theorem XiC_completed_strip (z : ℂ) (Hz : 0 < z.re) : XiC z = RHSc z := by
  have HD : Dc z = 0 := CZetaMarchH.region_reach Dc Dc_ptc Dc_holo Dc_vanish1 z Hz
  exact sub_eq_zero.1 HD

/-- ORACLE: spectral-theory/CZetaStripId.v : zetaC_zero_implies_XiC_zero.
`ζ(z) = 0 ⇒ XiC z = 0` on `Re z > 0`, `z ≠ 1`. -/
theorem zetaC_zero_implies_XiC_zero (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0)
    (Hz0 : zetaC z H0 H1 = 0) : XiC z = 0 := by
  rw [XiC_completed_strip z H0, RHSc, CZetaRegular6.BfnT_eq z H0 H1,
    ZetaFn.zF_eq z H0 H1, Hz0]
  ring

/-- ORACLE: spectral-theory/CZetaStripId.v : Cmul_eq0_l. -/
theorem Cmul_eq0_l (a b : ℂ) (Hab : a * b = 0) (Ha : a ≠ 0) : b = 0 :=
  (mul_eq_zero.1 Hab).resolve_left Ha

/-- ORACLE: spectral-theory/CZetaStripId.v : XiC_zero_iff_zetaC_zero.
`XiC z = 0 ↔ ζ(z) = 0` for `0 < Re z < 1`, given `GammaC(z/2) ≠ 0` (both extra hypotheses
are redundant: `xi_eq_zero_iff_zetaCont_eq_zero`). -/
theorem XiC_zero_iff_zetaC_zero (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (_Hlt : z.re < 1)
    (Hg : GammaC (halfz z) ≠ 0) : XiC z = 0 ↔ zetaC z H0 H1 = 0 := by
  refine ⟨fun HX => ?_, zetaC_zero_implies_XiC_zero z H0 H1⟩
  have HXQ : XiC z = ((2⁻¹ : ℝ) : ℂ) * z * (archexp z * GammaC (halfz z)) * (z - 1) * zF z := by
    rw [XiC_completed_strip z H0, RHSc, CZetaRegular6.BfnT_eq z H0 H1]; ring
  have HQ : ((2⁻¹ : ℝ) : ℂ) * z * (archexp z * GammaC (halfz z)) * (z - 1) ≠ 0 := by
    have hz : z ≠ 0 := by rintro rfl; simp at H0
    have hz1 : z - 1 ≠ 0 := fun h => H1 (by rw [← neg_sub, h, neg_zero])
    have ha : archexp z ≠ 0 := by rw [CZetaXiComplex.archexp_eq]; simp [Real.pi_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) (mul_ne_zero ha Hg)) hz1
  have HzF : zF z = 0 := Cmul_eq0_l _ _ (HXQ.symm.trans HX) HQ
  rwa [ZetaFn.zF_eq z H0 H1] at HzF

/-! ## Beyond Rocq -/

/-- `GammaC(z/2) ≠ 0` on `Re z > 0`: the hypothesis of `XiC_zero_iff_zetaC_zero` is free. -/
theorem GammaC_halfz_ne_zero (z : ℂ) (Hz : 0 < z.re) : GammaC (halfz z) ≠ 0 := by
  have hre : 0 < (halfz z).re := by rw [CZetaXiComplex.halfz_eq]; simp; linarith
  rw [GammaC_eq_Gamma _ hre]
  exact Complex.Gamma_ne_zero_of_re_pos hre

/-- **The strip identity with mathlib's objects**: `ξ(z) = z/2 · π^{−z/2} Γ(z/2) · Breg z` on
`Re z > 0` (including `z = 1`), `Breg = (z − 1)ζ(z)` regularised (`CZetaRegular.Breg`). -/
theorem xi_eq_Breg_strip (z : ℂ) (Hz : 0 < z.re) :
    TDLean.FE.xi z = z / 2 * (((Real.pi : ℝ) : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      * CZetaRegular.Breg z := by
  have hre : 0 < (halfz z).re := by rw [CZetaXiComplex.halfz_eq]; simp; linarith
  rw [← RiemannXiEntire.XiC_eq_xi, XiC_completed_strip z Hz, RHSc,
    CZetaRegular6.BfnT_eq_Breg z Hz, CZetaXiComplex.archexp_eq, GammaC_eq_Gamma _ hre,
    CZetaXiComplex.halfz_eq]
  push_cast; ring

/-- **`ξ(z) = 0 ↔ ζ(z) = 0` on `{Re z > 0} \ {1}`** (`TDLean.Zeta.zetaCont`), no hypothesis
on `Γ` or `Re z < 1`. -/
theorem xi_eq_zero_iff_zetaCont_eq_zero (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1) :
    TDLean.FE.xi z = 0 ↔ TDLean.Zeta.zetaCont z = 0 := by
  have H1' : 1 - z ≠ 0 := fun h => H1 (sub_eq_zero.1 h).symm
  have hdom : ZetaFn.inDom z := ⟨H0, H1'⟩
  by_cases hlt : z.re < 1
  · rw [← RiemannXiEntire.XiC_eq_xi, XiC_zero_iff_zetaC_zero z H0 H1' hlt
      (GammaC_halfz_ne_zero z H0), ← ZetaFn.zF_eq, ZetaFn.zF_eq_zetaCont hdom]
  · rw [← RiemannXiEntire.XiC_eq_xi, XiC_completed_strip z H0, RHSc,
      CZetaRegular6.BfnT_eq z H0 H1', ZetaFn.zF_eq_zetaCont hdom]
    have hz : z ≠ 0 := by rintro rfl; simp at H0
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 H1
    have ha : archexp z ≠ 0 := by rw [CZetaXiComplex.archexp_eq]; simp [Real.pi_ne_zero]
    have hg := GammaC_halfz_ne_zero z H0
    simp only [mul_eq_zero, ofReal_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, hz, ha, hg, hz1,
      false_or]

end TDLean.Spectral.CZetaStripId
