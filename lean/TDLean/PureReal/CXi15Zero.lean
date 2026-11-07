/-
  TDLean.PureReal.CXi15Zero -- **H141: a zero of `ζ` on the critical line at height between 0 and 15, with no axioms at
  all** (the parts of `TDLean.Constructive.CxXi15Zero` the RH chain uses): the ten certificate blocks of
  `TDLean.PureReal.PXi15` glued into `Re ∫₀³ g15 ≥ …` (`C.int15_lo`, `C.int15_03`), so `Re I(1/4 + 15i/2) ≥ 2/901`
  (`C.Iw15_re`) and **`Ξ(15) ≤ 0`** (`C.RXi15_nonpos`); with `Ξ(0) ≥ 1/4` and the local non-vanishing of `Ξ`
  (`C.zeta_line_zero_uc'`), the intermediate value theorem gives a real `t ∈ [0, 15]` (`C.zeta15`, a Cauchy sequence
  of rationals) with **`ζ(1/2 + it) = 0`** (**`C.zeta_zero_15`**).

  Guards: `TDLean/Audit/PureRealWave181.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PXi15B0
import TDLean.PureReal.PXi15B1
import TDLean.PureReal.PXi15B2
import TDLean.PureReal.PXi15B3
import TDLean.PureReal.PXi15B4
import TDLean.PureReal.PXi15B5
import TDLean.PureReal.PXi15B6
import TDLean.PureReal.PXi15B7
import TDLean.PureReal.PXi15B8
import TDLean.PureReal.PXi15B9
import TDLean.PureReal.CXiLocNZ
import TDLean.PureReal.CPiCert

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

set_option maxRecDepth 20000 in
/-- **`Re ∫₀³ g15`, glued from the ten blocks.** -/
theorem int15_lo : R.Le (R.ofQ (qD15 ⟨4097513086090, 0⟩ + qD15 ⟨0, 2129108633552⟩ + qD15 ⟨232978946864, 0⟩ + qD15 ⟨22584789673, 0⟩ + qD15 ⟨0, 3082303347⟩ + qD15 ⟨44474665, 0⟩ + qD15 ⟨117765, 0⟩ + qD15 ⟨0, 514⟩ + qD15 ⟨0, 104⟩ + qD15 ⟨0, 200⟩))
    (intI g15 g15_uci (qEnd_abs (j := 0) (by decide)) (qEnd_abs (j := 2000) (by decide))).re := by
  have x1 := pblk15_0_200_lo
  have x2 := glue15 (a := 0) (b := 200) (c := 400) (by decide) (by decide) (by decide) x1 pblk15_200_400_lo
  have x3 := glue15 (a := 0) (b := 400) (c := 600) (by decide) (by decide) (by decide) x2 pblk15_400_600_lo
  have x4 := glue15 (a := 0) (b := 600) (c := 800) (by decide) (by decide) (by decide) x3 pblk15_600_800_lo
  have x5 := glue15 (a := 0) (b := 800) (c := 1000) (by decide) (by decide) (by decide) x4 pblk15_800_1000_lo
  have x6 := glue15 (a := 0) (b := 1000) (c := 1200) (by decide) (by decide) (by decide) x5 pblk15_1000_1200_lo
  have x7 := glue15 (a := 0) (b := 1200) (c := 1400) (by decide) (by decide) (by decide) x6 pblk15_1200_1400_lo
  have x8 := glue15 (a := 0) (b := 1400) (c := 1600) (by decide) (by decide) (by decide) x7 pblk15_1400_1600_lo
  have x9 := glue15 (a := 0) (b := 1600) (c := 1800) (by decide) (by decide) (by decide) x8 pblk15_1600_1800_lo
  have x10 := glue15 (a := 0) (b := 1800) (c := 2000) (by decide) (by decide) (by decide) x9 pblk15_1800_2000_lo
  exact x10

/-- The same on `[0, 3]`. -/
theorem int15_03 : R.Le (R.ofQ (qn 2 * invSucc 900 + (qn 16 * U40 + qn 24 * U27)))
    (intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3)).re :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.le_of_le_of_eqv int15_lo (intI_endpoints g15_uci g15_uci g15_resp
    (by decide) (by decide) _ _ _ _).1)

theorem iw15_alg : Q.Eqv (qn 2 * invSucc 900)
    (qn 2 * invSucc 900 + (qn 16 * U40 + qn 24 * U27) + -(qn 16 * U40 + qn 24 * U27)) := by decide +kernel

/-- **`Re I(1/4 + 15i/2) ≥ 2/901`.** -/
theorem Iw15_re : R.Le (R.ofQ (qn 2 * invSucc 900)) (Iw v15).re := by
  have h := R.le_trans (R.add_le_add int15_03 (R.le_refl (-R.ofQ (qn 16 * U40 + qn 24 * U27))))
    (re_lower Iw_trunc15)
  refine R.le_trans (R.le_of_eqv ?_) h
  exact RE.eqv [] (e1 := .const (qn 2 * invSucc 900))
    (e2 := .add (.const (qn 2 * invSucc 900 + (qn 16 * U40 + qn 24 * U27)))
      (.neg (.const (qn 16 * U40 + qn 24 * U27)))) fun _ => iw15_alg

theorem rx15_alg : Q.Eqv (invSucc 1 + -((invSucc 3 + qn 15 * qn 15) * (qn 2 * invSucc 900))) 0 := by decide +kernel

/-- **`Ξ(15) ≤ 0`.** -/
theorem RXi15_nonpos : R.Le (RXi (R.ofQ (qn 15))) (R.ofQ 0) := by
  have hc : R.Eqv (R.ofQ (invSucc 3) + R.ofQ (qn 15) * R.ofQ (qn 15)) (R.ofQ (invSucc 3 + qn 15 * qn 15)) :=
    RE.eqv [] (e1 := .add (.const (invSucc 3)) (.mul (.const (qn 15)) (.const (qn 15))))
      (e2 := .const (invSucc 3 + qn 15 * qn 15)) fun _ => Q.eqv_refl' _
  have hm := R.mul_le_mul_ofQ (q := invSucc 3 + qn 15 * qn 15) (by decide) Iw15_re
  refine R.le_of_eqv_of_le (RXi_real (R.ofQ (qn 15))) (R.le_trans (R.add_le_add (R.le_refl _)
    (R.neg_le_neg (R.le_of_le_of_eqv hm (R.mul_respects (R.eqv_symm hc) (R.eqv_refl _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 3 + qn 15 * qn 15))
    (.const (qn 2 * invSucc 900))))) (e2 := .const 0) fun _ => rx15_alg

theorem hzc_nonneg (t : R) : R.Le (R.ofQ 0) (hzc t) := R.inv_nonneg _

theorem HZ_nonpos_of {t : R} (h : R.Le (R.ofQ 0) (RXi t)) : R.Le (HZ t) (R.ofQ 0) := by
  have p := R.mul_nonneg h (hzc_nonneg t)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg p) (R.le_of_eqv ?_))
  · exact RE.eqvQ [RXi t, hzc t] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
      (by decide +kernel)
  · exact RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)

theorem HZ_nonneg_of {t : R} (h : R.Le (RXi t) (R.ofQ 0)) : R.Le (R.ofQ 0) (HZ t) :=
  R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel)))
    (R.neg_le_neg h)) (hzc_nonneg t)

theorem z15hab : Q.Lt 0 (qn 15 + -0) := by decide
theorem z15hTa : Q.Le (-(qn 15)) 0 := by decide
theorem z15hTb : Q.Le (qn 15) (qn 15) := by decide
theorem z15hL : Q.Le (qn 15 + -0) (qn (14 + 1)) := by decide
theorem z15hZa : R.Le (HZ (R.ofQ 0)) (R.ofQ 0) :=
  HZ_nonpos_of (R.le_trans (R.ofQ_le (by decide)) RXi0_pos)
theorem z15hZb : R.Le (R.ofQ 0) (HZ (R.ofQ (qn 15))) := HZ_nonneg_of RXi15_nonpos

/-- **The certified zero**: a real `t ∈ [0, 15]` (a Cauchy sequence of rationals). -/
def zeta15 : R := zZero' z15hab z15hZa z15hZb (xiLocNZ' z15hTa z15hTb) z15hL

/-- **`ζ(1/2 + i·zeta15) = 0` with `0 ≤ zeta15 ≤ 15`**, checked by machine. -/
theorem zeta_zero_15 : Eqv (zLine zeta15) (ofR (R.ofQ 0)) ∧ R.Eqv (RXi zeta15) (R.ofQ 0) ∧
    R.Le (R.ofQ 0) zeta15 ∧ R.Le zeta15 (R.ofQ (qn 15)) :=
  have r := zeta_line_zero_uc' z15hab z15hTa z15hTb z15hL z15hZa z15hZb
  ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩

end C

end TDLean.PureReal
