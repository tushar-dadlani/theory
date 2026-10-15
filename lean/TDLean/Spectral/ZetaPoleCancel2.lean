/-
  TDLean.Spectral.ZetaPoleCancel2

  ORACLE: spectral-theory/ZetaPoleCancel2.v

  WHAT THE ROCQ FILE PROVES. `ZetaPoleCancel.Bfn = (s − 1)·zF s` is `0` at `s = 1` (`zF 1 = 0`
  by definition), so the old `PhiMinus = −B'/B` is junk there. The file rewires to the
  total regular part `BfnT` (`CZetaRegular6`, `BfnT 1 = 1`, holomorphic on `Re s > 0`):
  * `Bfn = BfnT` off `1` (`Bfn_BfnT_off1`); `BfnT ≠ 0` near `1` (`BfnT_ne0_near1`);
  * `BderivT` (`ellsum` at `1`, `Bderiv` elsewhere) is the derivative of `BfnT` on `Re s > 0`
    (`BderivT_spec`) and is itself holomorphic there (`BderivT_holo`): off `1` from
    `ZetaPoleCancel.Bderiv_deriv`, at `1` via the rescale `w ↦ 1 + w/10` (`Vres`, `wmap`),
    the radial cutoff `Vcut = gcut Vres 3 4` and `CDerivHoloDisk.holo_deriv_fun_radius`;
  * `PhiMinusT = −BderivT/BfnT` is holomorphic wherever `Re s > 0` and `BfnT s ≠ 0`
    (`phi_minusT_holo`), at `1` (`phi_minusT_at1`), on a disc around `1`
    (`phi_minusT_holo_near1`), equals `PhiMinus` off `1` (`phi_minusT_eq`); and
    `old_Bfn_broken_at1`: `Bfn 1 = 0`, `BfnT 1 ≠ 0`.
  All 28 Rocq results and the 5 definitions are ported with their names.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z` (DICTIONARY, exact), as in
  `CZetaRegular6`/`CCutoff`/`CGcutCont`; `RtoC (/10)` is `(10⁻¹ : ℂ)`; `Cmod` is `‖·‖`;
  `Ceq_dec` is classical `if`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `BderivT_eq_deriv`: `BderivT = deriv BfnT` on `Re s > 0`; `differentiableOn_BderivT`.
  * `BderivT_eq_poleFactorDeriv`, `PhiMinusT_eq_poleCancel`: on `Re s > 0`, `PhiMinusT` is
    `ZetaPoleCancel.poleCancel = −B'/B` with `B = TDLean.Zeta.zetaPoleFactor = (s − 1)ζ(s)`;
    `PhiMinusT_one`: `PhiMinusT 1 = −γ` (Euler–Mascheroni), the value of `−ζ'/ζ − 1/(s−1)`
    at the cancelled pole.

  FINDINGS. All theorems true as stated, none vacuous. The header's "PhiMinus is holomorphic
  on {Re s > 0} INCLUDING s = 1" over-states them: holomorphy is proved only where
  `BfnT s ≠ 0`, i.e. `s = 1` or `ζ(s) ≠ 0`, plus a disc around `1`. Holomorphy on all of
  `Re s > 0` would say ζ has no zeros with `0 < Re s < 1`, which is false (ζ has zeros on
  the critical line); nothing here locates or excludes zeros. The construction at `1` is a
  roundabout proof of "the derivative of a holomorphic function is holomorphic"
  (`CDerivHoloDisk.holo_deriv_fun_open`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaPoleCancel
import TDLean.Spectral.CZetaRegular6
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CGcutCont
import TDLean.Spectral.CCutoff
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.Holomorphic

namespace TDLean.Spectral.ZetaPoleCancel2

open Complex Filter Topology Set
open TDLean.Spectral.ZetaFn (zF inDom)
open TDLean.Spectral.ZetaPoleCancel (Bfn Bderiv Bderiv2 PhiMinus)
open TDLean.Spectral.CZetaRegular6 (BfnT BfnT_at1 BfnT_eq BfnT_deriv1 BfnT_holo)
open TDLean.Spectral.CZetaRegular2 (ellsum)
open TDLean.Spectral.CGcutCont (gcut)
open TDLean.Spectral.CCutoff (is_Cderiv_ext_local)

/-! ## Small geometric helpers -/

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Rabs_Re_le2. -/
theorem Rabs_Re_le2 (c : ℂ) : |c.re| ≤ ‖c‖ := abs_re_le_norm c

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Cmod_minus_sym. -/
theorem Cmod_minus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : C1_ne_C0. -/
theorem C1_ne_C0 : (1 : ℂ) ≠ 0 := one_ne_zero

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Cmod_pos_ne. -/
theorem Cmod_pos_ne (c : ℂ) (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : ne_C1_sub. -/
theorem ne_C1_sub (z : ℂ) (hne : z ≠ 1) : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : ne_C1_sub'. -/
theorem ne_C1_sub' (z : ℂ) (hne : z ≠ 1) : z - 1 ≠ 0 := sub_ne_zero.2 hne

/-- A point within `Re z` of `z` (with `0 < Re z`) has positive real part. -/
private theorem re_pos_of_near {z w : ℂ} (r : ℝ) (hr : r ≤ z.re) (hw : ‖w - z‖ < r) :
    0 < w.re := by
  have hb := Rabs_Re_le2 (w - z)
  rw [sub_re] at hb
  linarith [neg_abs_le (w.re - z.re)]

/-! ## M1. The two `B`'s agree off `1`; `BfnT ≠ 0` near `1` -/

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Bfn_BfnT_off1. -/
theorem Bfn_BfnT_off1 (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : Bfn s = BfnT s :=
  (BfnT_eq s H0 H1).symm

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BfnT_ne0_near1. -/
theorem BfnT_ne0_near1 : ∃ r, 0 < r ∧ ∀ w, ‖w - 1‖ < r → BfnT w ≠ 0 := by
  obtain ⟨del, hdel, hnb⟩ :=
    CHoloCalculus.Cderiv_nonzero_nbhd BfnT_deriv1 (by rw [BfnT_at1]; exact C1_ne_C0)
  refine ⟨del, hdel, fun w hw => ?_⟩
  have := hnb (w - 1) hw
  rwa [add_sub_cancel] at this

/-! ## M2a. The total derivative function -/

open Classical in
/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT. `ellsum` at `1`, `Bderiv` elsewhere. -/
noncomputable def BderivT (s : ℂ) : ℂ := if s = 1 then (ellsum : ℂ) else Bderiv s

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_at1. -/
theorem BderivT_at1 : BderivT 1 = (ellsum : ℂ) := by simp [BderivT]

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_off1. -/
theorem BderivT_off1 (s : ℂ) (hs : s ≠ 1) : BderivT s = Bderiv s := by simp [BderivT, hs]

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_spec.
`BderivT` is the derivative of `BfnT` at every point of `Re s > 0`. -/
theorem BderivT_spec (z : ℂ) (hz : 0 < z.re) : HasDerivAt BfnT (BderivT z) z := by
  by_cases he : z = 1
  · subst he; rw [BderivT_at1]; exact BfnT_deriv1
  rw [BderivT_off1 z he]
  have hcm := Cmod_pos_ne _ (ne_C1_sub' z he)
  have hr : 0 < min z.re ‖z - 1‖ := lt_min hz hcm
  refine CZetaRegular6.is_Cderiv_congr_local BfnT Bfn z _ _ hr (fun w hw => ?_)
    ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1
      (ZetaPoleCancel.B_deriv z ⟨hz, ne_C1_sub z he⟩))
  have hw1 : ‖w - z‖ < z.re := hw.trans_le (min_le_left _ _)
  have hw2 : ‖w - z‖ < ‖z - 1‖ := hw.trans_le (min_le_right _ _)
  have hwne : 1 - w ≠ 0 := by
    refine ne_C1_sub w fun h => ?_
    subst h; rw [Cmod_minus_sym] at hw2; exact lt_irrefl _ hw2
  exact (Bfn_BfnT_off1 w (re_pos_of_near _ le_rfl hw1) hwne).symm

/-! ## M2b. `BderivT` is holomorphic away from `1` -/

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_holo_off1. -/
theorem BderivT_holo_off1 (z : ℂ) (hz : 0 < z.re) (hne : z ≠ 1) :
    ∃ d, HasDerivAt BderivT d z := by
  have H1 := ne_C1_sub z hne
  have hcm := Cmod_pos_ne _ (ne_C1_sub' z hne)
  refine ⟨Bderiv2 z hz H1, is_Cderiv_ext_local hcm (fun w hw => ?_)
    ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (ZetaPoleCancel.Bderiv_deriv z hz H1))⟩
  refine BderivT_off1 w fun h => ?_
  subst h; rw [Cmod_minus_sym] at hw; exact lt_irrefl _ hw

/-! ## M2c. `BderivT` is holomorphic at `1` -/

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vres. `w ↦ BfnT (w/10 + 1)`. -/
noncomputable def Vres (w : ℂ) : ℂ := BfnT ((10⁻¹ : ℂ) * w + 1)

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vcut. The radial cutoff of `Vres`. -/
noncomputable def Vcut : ℂ → ℂ := gcut Vres 3 4

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : wmap. `s ↦ 10 s − 10`. -/
def wmap (s : ℂ) : ℂ := 10 * s + -(10 * 1)

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : wmap_alt. -/
theorem wmap_alt (s : ℂ) : wmap s = 10 * (s - 1) := by unfold wmap; ring

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : wmap_mod. -/
theorem wmap_mod (s : ℂ) : ‖wmap s‖ = 10 * ‖s - 1‖ := by
  rw [wmap_alt, norm_mul]; norm_num

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : wmap_back. -/
theorem wmap_back (s : ℂ) : (10⁻¹ : ℂ) * wmap s + 1 = s := by
  unfold wmap; field_simp; ring

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vres_holo. -/
theorem Vres_holo (w : ℂ) (hw : ‖w‖ < 10) : ∃ d, HasDerivAt Vres d w := by
  have hRe : 0 < ((10⁻¹ : ℂ) * w + 1).re := by
    have hb := Rabs_Re_le2 w
    have : ((10⁻¹ : ℂ) * w + 1).re = w.re / 10 + 1 := by simp; ring
    rw [this]; linarith [neg_abs_le w.re]
  obtain ⟨d, hd⟩ := BfnT_holo _ hRe
  exact ⟨_, Holomorphic.Cderiv_comp_affine hd⟩

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vcut_eq. -/
theorem Vcut_eq (w : ℂ) (hw : ‖w‖ < 3) : Vcut w = Vres w :=
  CGcutCont.gcut_one (by norm_num) w hw.le

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vcut_holo. -/
theorem Vcut_holo (w : ℂ) (hw : ‖w‖ < 3) : ∃ d, HasDerivAt Vcut d w :=
  CGcutCont.gcut_holo (R2 := 10) (by norm_num) (by norm_num) Vres_holo w hw

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vcut_ptcont. -/
theorem Vcut_ptcont (z : ℂ) (eps : ℝ) (he : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖Vcut z' - Vcut z‖ < eps :=
  CGcutCont.gcut_cmod_cont (R2 := 10) (by norm_num) (by norm_num) Vres_holo z eps he

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : Vres_deriv_of_Vcut. -/
theorem Vres_deriv_of_Vcut (Vp : ℂ → ℂ) (HVp : ∀ w, ‖w‖ < 1 → HasDerivAt Vcut (Vp w) w)
    (w : ℂ) (hw : ‖w‖ < 1) : HasDerivAt Vres (Vp w) w := by
  refine is_Cderiv_ext_local (r := 3 - ‖w‖) (by linarith) (fun v hv => ?_) (HVp w hw)
  have : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
  exact (Vcut_eq v (by linarith)).symm

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_eq_Vp.
Near `1`, `BderivT s = 10 · Vp (wmap s)`. -/
theorem BderivT_eq_Vp (Vp : ℂ → ℂ) (HVp : ∀ w, ‖w‖ < 1 → HasDerivAt Vcut (Vp w) w)
    (s : ℂ) (hs : ‖s - 1‖ < 10⁻¹) : BderivT s = 10 * Vp (wmap s) := by
  have hwm : ‖wmap s‖ < 1 := by rw [wmap_mod]; linarith
  have hsRe : 0 < s.re := by
    have := re_pos_of_near (z := 1) (w := s) 10⁻¹ (by norm_num) hs
    exact this
  have hpt : HasDerivAt BfnT (BderivT s) ((10⁻¹ : ℂ) * wmap s + 1) := by
    rw [wmap_back]; exact BderivT_spec s hsRe
  have hchain : HasDerivAt Vres ((10⁻¹ : ℂ) * BderivT s) (wmap s) :=
    Holomorphic.Cderiv_comp_affine hpt
  have heq := CDerivUnique.is_Cderiv_unique (Vres_deriv_of_Vcut Vp HVp _ hwm) hchain
  rw [heq]; field_simp

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_holo_at1. -/
theorem BderivT_holo_at1 : ∃ d, HasDerivAt BderivT d 1 := by
  obtain ⟨Vp, HVp1, HVp2⟩ := CDerivHoloDisk.holo_deriv_fun_radius Vcut 1 one_pos Vcut_ptcont
    fun z hz => Vcut_holo z (by linarith)
  obtain ⟨dVp, HdVp⟩ := HVp2 0 (by simp)
  have HVp' : HasDerivAt Vp dVp (10 * 1 + -(10 * 1)) := by
    rw [show (10 * 1 + -(10 * 1) : ℂ) = 0 by ring]; exact HdVp
  have HGd : HasDerivAt (fun w => Vp (wmap w)) (10 * dVp) 1 :=
    Holomorphic.Cderiv_comp_affine HVp'
  exact ⟨_, is_Cderiv_ext_local (r := 10⁻¹) (by norm_num)
    (fun w hw => BderivT_eq_Vp Vp HVp1 w hw) (HGd.const_mul 10)⟩

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : BderivT_holo.
`BderivT` is holomorphic on all of `Re s > 0`, `s = 1` included. -/
theorem BderivT_holo (z : ℂ) (hz : 0 < z.re) : ∃ d, HasDerivAt BderivT d z := by
  by_cases he : z = 1
  · subst he; exact BderivT_holo_at1
  · exact BderivT_holo_off1 z hz he

/-! ## M3. `PhiMinusT`, the `1`-inclusive replacement for `PhiMinus` -/

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : PhiMinusT. `−BderivT/BfnT`. -/
noncomputable def PhiMinusT (s : ℂ) : ℂ := -(BderivT s * (BfnT s)⁻¹)

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : phi_minusT_holo.
Holomorphic at every `z` with `Re z > 0` **and** `BfnT z ≠ 0`. -/
theorem phi_minusT_holo (z : ℂ) (hz : 0 < z.re) (hne : BfnT z ≠ 0) :
    ∃ d, HasDerivAt PhiMinusT d z := by
  obtain ⟨d2, hd2⟩ := BderivT_holo z hz
  exact ⟨_, (CHoloCalculus.Cderiv_div hd2 (BderivT_spec z hz) hne).neg⟩

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : phi_minusT_at1. -/
theorem phi_minusT_at1 : ∃ d, HasDerivAt PhiMinusT d 1 :=
  phi_minusT_holo 1 (by simp) (by rw [BfnT_at1]; exact C1_ne_C0)

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : phi_minusT_holo_near1. -/
theorem phi_minusT_holo_near1 :
    ∃ r, 0 < r ∧ ∀ w, ‖w - 1‖ < r → ∃ d, HasDerivAt PhiMinusT d w := by
  obtain ⟨r0, hr0, hne⟩ := BfnT_ne0_near1
  refine ⟨min r0 1, lt_min hr0 one_pos, fun w hw => ?_⟩
  have hw1 : ‖w - 1‖ < 1 := hw.trans_le (min_le_right _ _)
  exact phi_minusT_holo w (re_pos_of_near (z := 1) 1 (by simp) hw1)
    (hne w (hw.trans_le (min_le_left _ _)))

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : phi_minusT_eq.
`PhiMinusT = PhiMinus` wherever the old one is meaningful. -/
theorem phi_minusT_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : PhiMinusT s = PhiMinus s := by
  have hs1 : s ≠ 1 := fun h => H1 (by rw [h]; ring)
  rw [PhiMinusT, PhiMinus, BderivT_off1 s hs1, ← Bfn_BfnT_off1 s H0 H1]

/-- ORACLE: spectral-theory/ZetaPoleCancel2.v : old_Bfn_broken_at1. -/
theorem old_Bfn_broken_at1 : Bfn 1 = 0 ∧ BfnT 1 ≠ 0 :=
  ⟨by simp [Bfn], by rw [BfnT_at1]; exact C1_ne_C0⟩

/-! ## Beyond Rocq: identifications -/

/-- `BderivT` is mathlib's `deriv BfnT` on `Re s > 0`. -/
theorem BderivT_eq_deriv (z : ℂ) (hz : 0 < z.re) : BderivT z = deriv BfnT z :=
  (BderivT_spec z hz).deriv.symm

/-- `BderivT_holo` in mathlib's form. -/
theorem differentiableOn_BderivT : DifferentiableOn ℂ BderivT {s : ℂ | 0 < s.re} :=
  fun z hz => (BderivT_holo z hz).choose_spec.differentiableAt.differentiableWithinAt

/-- On `Re s > 0`, `BderivT` is the derivative of `zetaPoleFactor = (s − 1)ζ(s)`. -/
theorem BderivT_eq_poleFactorDeriv (z : ℂ) (hz : 0 < z.re) :
    BderivT z = ZetaPoleCancel.poleFactorDeriv z := by
  have h : HasDerivAt TDLean.Zeta.zetaPoleFactor (BderivT z) z :=
    (BderivT_spec z hz).congr_of_eventuallyEq (by
      filter_upwards [CZetaRegular6.re_pos_mem_nhds hz] with s hs
      exact (CZetaRegular6.BfnT_eq_Breg s hs).symm)
  exact h.unique (ZetaPoleCancel.hasDerivAt_poleFactor hz)

/-- **On `Re s > 0`, `PhiMinusT` is `ZetaPoleCancel.poleCancel = −B'/B`** with
`B = zetaPoleFactor`, i.e. `−ζ'/ζ − 1/(s−1)` away from `1` and zeros of ζ. -/
theorem PhiMinusT_eq_poleCancel (s : ℂ) (hs : 0 < s.re) :
    PhiMinusT s = ZetaPoleCancel.poleCancel s := by
  rw [PhiMinusT, ZetaPoleCancel.poleCancel, BderivT_eq_poleFactorDeriv s hs,
    CZetaRegular6.BfnT_eq_Breg s hs, div_eq_mul_inv]
  rfl

/-- `PhiMinusT 1 = −γ` (Euler–Mascheroni), the cancelled-pole value. -/
theorem PhiMinusT_one : PhiMinusT 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [PhiMinusT_eq_poleCancel 1 (by simp), ZetaPoleCancel.poleCancel_one]

end TDLean.Spectral.ZetaPoleCancel2
