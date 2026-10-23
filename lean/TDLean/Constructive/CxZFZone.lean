/-
  TDLean.Constructive.CxZFZone -- **W294c: the zone around a point near `1 + iT`**.

  For `w` with `‖w − (σ₀ + iy₀)‖ ≤ 1/2`, `1 ≤ σ₀ ≤ 3/2`, `|y₀ − T| ≤ 3/5`, `T ≥ 6` (`Cx.zone_of`):
  `w` is within `4` of the model centre `9/8 + iT`, `‖w‖ ≤ T + 6`, `‖w − 1‖ ≥ 1`, `Re w ≥ 1/2` (so `w` is
  in the strip and in the clamp box of half-width `1/2`): every condition the model and `η` need.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFModelG

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem abs_sub_le_Q {x : R} {a d : Q} (h1 : R.Le (R.ofQ (a + -d)) x) (h2 : R.Le x (R.ofQ (a + d))) :
    R.Le (R.abs (x + -R.ofQ a)) (R.ofQ d) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (a + d)) (.neg (.const a))) (e2 := .const d) fun v => by qrc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const a))))
      (e2 := .add (.const a) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const a) (.neg (.const (a + -d))))
          (e2 := .const d) fun v => by qrc))))

theorem coord_lo {x : R} {a r : Q} (h : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ r)) : R.Le (R.ofQ (a + -r)) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -r)) (e2 := .add (.const a) (.neg (.const r))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' (-(x + -R.ofQ a)))
      (R.le_of_eqv (R.abs_neg_eqv _))) h))) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.const a) (.neg (.neg (.add (.var 0) (.neg (.const a)))))) (e2 := .var 0) fun v => by qrc)))

theorem coord_hi {x : R} {a r : Q} (h : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ r)) : R.Le x (R.ofQ (a + r)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const a) (.add (.var 0) (.neg (.const a))))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) h))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const a) (.const r)) (e2 := .const (a + r)) fun _ => Q.eqv_refl _)))

abbrev qZ35 : Q := ⟨3, 5, by decide⟩
abbrev qZ32 : Q := ⟨3, 2, by decide⟩
abbrev qZ1110 : Q := ⟨11, 10, by decide⟩
abbrev qZ78 : Q := ⟨7, 8, by decide⟩

/-- The zone facts. -/
structure Zone (T : Nat) (w : Cx) : Prop where
  hu : R.Le (norm (w + -zcT T)) (R.ofQ (mq 4))
  hS : R.Le (norm w) (R.ofQ (mq (T + 6)))
  hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -ofR (R.ofQ 1)))
  hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) (w.re + R.ofQ (mq 4))
  hs : ZStrip 1 w

/-- **Points near `σ₀ + iy₀` are in the zone of the model at height `T`.** -/
theorem zone_of {T : Nat} (hT : 6 ≤ T) {σ0 y0 : Q} (hσ1 : Q.Le 1 σ0) (hσ2 : Q.Le σ0 qZ32)
    (hy1 : Q.Le (mq T + -qZ35) y0) (hy2 : Q.Le y0 (mq T + qZ35)) {w : Cx}
    (hw : R.Le (norm (w + -ctr σ0 y0)) (R.ofQ (invSucc 1))) : Zone T w := by
  have hre := R.le_trans (abs_re_le (w + -ctr σ0 y0)) hw
  have him := R.le_trans (abs_im_le (w + -ctr σ0 y0)) hw
  have x1 := coord_lo hre
  have x2 := coord_hi hre
  have y1 := coord_lo him
  have y2 := coord_hi him
  have rx1 : R.Le (R.ofQ (invSucc 1)) w.re :=
    R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 1) (1 + -invSucc 1)) (Q.add_le_add hσ1 (Q.le_refl _)))) x1
  have rx2 : R.Le w.re (R.ofQ 2) :=
    R.le_trans x2 (R.ofQ_le (Q.le_trans (Q.add_le_add hσ2 (Q.le_refl _)) (by decide : Q.Le (qZ32 + invSucc 1) 2)))
  have lin1 : Q.Le (mq T + -qZ1110) ((mq T + -qZ35) + -invSucc 1) := by
    unfold Q.Le mq ofInt invSucc; simp only [qZ35, qZ1110, add_num, add_den, neg_num, neg_den]; push_cast; omega
  have lin2 : Q.Le ((mq T + qZ35) + invSucc 1) (mq T + qZ1110) := by
    unfold Q.Le mq ofInt invSucc; simp only [qZ35, qZ1110, add_num, add_den, neg_num, neg_den]; push_cast; omega
  have ry1 : R.Le (R.ofQ (mq T + -qZ1110)) w.im :=
    R.le_trans (R.ofQ_le (Q.le_trans lin1 (Q.add_le_add hy1 (Q.le_refl _)))) y1
  have ry2 : R.Le w.im (R.ofQ (mq T + qZ1110)) :=
    R.le_trans y2 (R.ofQ_le (Q.le_trans (Q.add_le_add hy2 (Q.le_refl _)) lin2))
  refine ⟨?_, ?_, ?_, ?_, rx1⟩
  · have a1 : R.Le (R.abs (w.re + -R.ofQ σc)) (R.ofQ qZ78) :=
      abs_sub_le_Q (R.le_trans (R.ofQ_le (by unfold σc; decide)) rx1) (R.le_trans rx2 (R.ofQ_le (by unfold σc; decide)))
    have a2 : R.Le (R.abs (w.im + -R.ofQ (mq T))) (R.ofQ qZ1110) := abs_sub_le_Q ry1 ry2
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const qZ78) (.const qZ1110)) (e2 := .const (qZ78 + qZ1110)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (by decide)))
  · have a1 : R.Le (R.abs w.re) (R.ofQ 2) :=
      R.abs_le_of_both rx2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (invSucc 1))) rx1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by decide))))
    have a2 : R.Le (R.abs w.im) (R.ofQ (mq T + qZ1110)) :=
      R.abs_le_of_both ry2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only [qZ1110, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den, neg_num, neg_den]; push_cast; omega)) ry1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ1110, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega))))
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 2) (.const (mq T + qZ1110))) (e2 := .const (2 + (mq T + qZ1110)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ1110, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega)))
  · have hk1 : Q.Le (invSucc 0) (mq T + -qZ1110) := by
      unfold Q.Le mq ofInt invSucc; simp only [qZ1110, add_num, add_den, neg_num, neg_den]; push_cast; omega
    refine R.le_trans (R.le_trans (R.ofQ_le hk1) ry1) (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)) (R.le_trans (R.le_abs_self' _) (abs_im_le _)))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
      (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
        (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
          (R.add_le_add rx1 (R.le_refl _))))

end Cx

end TDLean.Constructive
