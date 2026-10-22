/-
  TDLean.Constructive.CxXi15Zero -- **a certified zero of `ζ` on the critical line, `0 ≤ t ≤ 15`**.

  The ten kernel-checked blocks give `Re ∫₀³ g15 ≥ 2/901 + 10^{−10}·(…)`; with the truncation
  `Cx.Iw_trunc15`, `Re I(1/4 + 15i/2) ≥ 2/901`, hence `Ξ(15) = 1/2 − (901/4)·Re I ≤ 0`, while
  `Ξ(0) ≥ 1/4` (`Cx.RXi0_pos`). So Hardy's `Z` changes sign on `[0, 15]`, and the exact
  intermediate value theorem with the local non-vanishing of `Ξ` (`Cx.zeta_line_zero_uc'`) gives
  a real `t ∈ [0, 15]`, as a Cauchy sequence of rationals, with `ζ(1/2 + it) = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi15C0
import TDLean.Constructive.CxXi15C1
import TDLean.Constructive.CxXi15C2
import TDLean.Constructive.CxXi15C3
import TDLean.Constructive.CxXi15C4
import TDLean.Constructive.CxXi15C5
import TDLean.Constructive.CxXi15C6
import TDLean.Constructive.CxXi15C7
import TDLean.Constructive.CxXi15C8
import TDLean.Constructive.CxXi15C9

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`Re ∫₀³ g15`, glued from the ten blocks.** -/
theorem int15_lo : R.Le (R.ofQ (qD (4097513086090) + qD (-2129108633552) + qD (232978946864) + qD (22584789673) + qD (-3082303347) + qD (44474665) + qD (117765) + qD (-514) + qD (-104) + qD (-200)))
    (intI g15 g15_uci (qEnd_abs (j := 0) (by decide)) (qEnd_abs (j := 2000) (by decide))).re := by
  have x1 := blk15_0_lo
  have x2 := glue15 (a := 0) (b := 200) (c := 400) (by decide) (by decide) (by decide) x1 blk15_1_lo
  have x3 := glue15 (a := 0) (b := 400) (c := 600) (by decide) (by decide) (by decide) x2 blk15_2_lo
  have x4 := glue15 (a := 0) (b := 600) (c := 800) (by decide) (by decide) (by decide) x3 blk15_3_lo
  have x5 := glue15 (a := 0) (b := 800) (c := 1000) (by decide) (by decide) (by decide) x4 blk15_4_lo
  have x6 := glue15 (a := 0) (b := 1000) (c := 1200) (by decide) (by decide) (by decide) x5 blk15_5_lo
  have x7 := glue15 (a := 0) (b := 1200) (c := 1400) (by decide) (by decide) (by decide) x6 blk15_6_lo
  have x8 := glue15 (a := 0) (b := 1400) (c := 1600) (by decide) (by decide) (by decide) x7 blk15_7_lo
  have x9 := glue15 (a := 0) (b := 1600) (c := 1800) (by decide) (by decide) (by decide) x8 blk15_8_lo
  have x10 := glue15 (a := 0) (b := 1800) (c := 2000) (by decide) (by decide) (by decide) x9 blk15_9_lo
  exact x10

/-- The same on `[0, 3]`. -/
theorem int15_03 : R.Le (R.ofQ (mq 2 * invSucc 900 + (mq 16 * U40 + mq 24 * U27)))
    (intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3)).re :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_of_le_of_eqv int15_lo (intI_endpoints g15_uci g15_uci g15_resp
    (by decide) (by decide) _ _ _ _).1)

/-- **`Re I(1/4 + 15i/2) ≥ 2/901`.** -/
theorem Iw15_re : R.Le (R.ofQ (mq 2 * invSucc 900)) (Iw v15).re := by
  have h := R.le_trans (R.add_le_add int15_03 (R.le_refl (-R.ofQ (mq 16 * U40 + mq 24 * U27))))
    (re_lower Iw_trunc15)
  refine R.le_trans (R.le_of_eqv ?_) h
  exact RE.eqv [] (e1 := .const (mq 2 * invSucc 900))
    (e2 := .add (.const (mq 2 * invSucc 900 + (mq 16 * U40 + mq 24 * U27)))
      (.neg (.const (mq 16 * U40 + mq 24 * U27)))) fun _ =>
      (by decide : Q.Eqv (mq 2 * invSucc 900)
        (mq 2 * invSucc 900 + (mq 16 * U40 + mq 24 * U27) + -(mq 16 * U40 + mq 24 * U27)))

/-- **`Ξ(15) ≤ 0`.** -/
theorem RXi15_nonpos : R.Le (RXi (R.ofQ (mq 15))) (R.ofQ 0) := by
  have hc : R.Eqv (R.ofQ (invSucc 3) + R.ofQ (mq 15) * R.ofQ (mq 15)) (R.ofQ (invSucc 3 + mq 15 * mq 15)) :=
    RE.eqv [] (e1 := .add (.const (invSucc 3)) (.mul (.const (mq 15)) (.const (mq 15))))
      (e2 := .const (invSucc 3 + mq 15 * mq 15)) fun _ => Q.eqv_refl _
  have hm := R.mul_le_mul_ofQ (q := invSucc 3 + mq 15 * mq 15) (by decide) Iw15_re
  refine R.le_of_eqv_of_le (RXi_real (R.ofQ (mq 15))) (R.le_trans (R.add_le_add (R.le_refl _)
    (R.neg_le_neg (R.le_of_le_of_eqv hm (R.mul_respects (R.eqv_symm hc) (R.eqv_refl _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 3 + mq 15 * mq 15))
    (.const (mq 2 * invSucc 900))))) (e2 := .const 0) fun _ =>
      (by decide : Q.Eqv (invSucc 1 + -((invSucc 3 + mq 15 * mq 15) * (mq 2 * invSucc 900))) 0)

theorem HZ_nonpos_of {t : R} (h : R.Le (R.ofQ 0) (RXi t)) : R.Le (HZ t) (R.ofQ 0) := by
  have p := R.mul_nonneg h (R.inv_nonneg _ (R.sqrtP_pos (normSq (zPf t)) (pbP t)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg p) (R.le_of_eqv ?_))
  · exact RE.eqv [RXi t, hzc t] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
      fun v => by qring
  · exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrh2

theorem HZ_nonneg_of {t : R} (h : R.Le (RXi t) (R.ofQ 0)) : R.Le (R.ofQ 0) (HZ t) :=
  R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrh2))
    (R.neg_le_neg h)) (R.inv_nonneg _ (R.sqrtP_pos (normSq (zPf t)) (pbP t)))

theorem z15hab : Q.Lt 0 (mq 15 + -0) := by decide
theorem z15hTa : Q.Le (-(mq 15)) 0 := by decide
theorem z15hTb : Q.Le (mq 15) (mq 15) := by decide
theorem z15hL : Q.Le (mq 15 + -0) (mq (14 + 1)) := by decide
theorem z15hZa : R.Le (HZ (R.ofQ 0)) (R.ofQ 0) :=
  HZ_nonpos_of (R.le_trans (R.ofQ_le (by decide)) RXi0_pos)
theorem z15hZb : R.Le (R.ofQ 0) (HZ (R.ofQ (mq 15))) := HZ_nonneg_of RXi15_nonpos

/-- **The certified zero**: a real `t ∈ [0, 15]` (a Cauchy sequence of rationals). -/
def zeta15 : R := zZero' z15hab z15hZa z15hZb (xiLocNZ' z15hTa z15hTb) z15hL

/-- **`ζ(1/2 + i·zeta15) = 0` with `0 ≤ zeta15 ≤ 15`**, checked by machine. -/
theorem zeta_zero_15 : Eqv (zLine zeta15) (ofR (R.ofQ 0)) ∧ R.Eqv (RXi zeta15) (R.ofQ 0) ∧
    R.Le (R.ofQ 0) zeta15 ∧ R.Le zeta15 (R.ofQ (mq 15)) :=
  have r := zeta_line_zero_uc' z15hab z15hTa z15hTb z15hL z15hZa z15hZb
  ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩

end Cx

end TDLean.Constructive
