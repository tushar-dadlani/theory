/-
  TDLean.PureReal.CTuringGam308 -- **H333: the Γ-factor rectangles of Turing's bound, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringGam` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave433.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringDom308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem grow_neg_le : Q.Le (-invSucc 15) (invSucc 15) := by decide

/-- The rectangle grown by `1/16` on every side. -/
abbrev rGrow (r : Rct) : Rct :=
  ⟨r.x1 + -invSucc 15, r.x2 + invSucc 15, r.y1 + -invSucc 15, r.y2 + invSucc 15,
    Q.add_lt_add_of_lt_of_le r.hx grow_neg_le, Q.add_lt_add_of_lt_of_le r.hy grow_neg_le⟩

theorem grow_lo {a d : Q} {u v w : R} (h : R.Le (R.ofQ a) u) (hv : R.Le (R.abs v) (R.ofQ d)) (e : R.Eqv (u + v) w) :
    R.Le (R.ofQ (a + -d)) w :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -d)) (e2 := .add (.const a) (.neg (.const d))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add h (R.le_trans (R.neg_le_neg hv) (neg_abs_le v))) (R.le_of_eqv e))

theorem grow_hi {b d : Q} {u v w : R} (h : R.Le u (R.ofQ b)) (hv : R.Le (R.abs v) (R.ofQ d)) (e : R.Eqv (u + v) w) :
    R.Le w (R.ofQ (b + d)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add h (R.le_trans (R.le_abs_self' v) hv))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.const d)) (e2 := .const (b + d)) fun _ => Q.eqv_refl' _)))

theorem rho63 : Q.Eqv (qn 4 * rho 63) (invSucc 15) := by decide

/-- Discs of radius `4ρ₆₃` around points of `r` lie in the grown rectangle. -/
theorem grow_DB {r : Rct} {z : C} (hz : r.In z) {w : C} (hw : DB z 63 w) : (rGrow r).In w := by
  have hn : R.Le (n1 (w + -z)) (R.ofQ (invSucc 15)) := R.le_trans hw (R.le_of_eqv (R.ofQ_eqv rho63))
  have hr := R.le_trans (abs_re_le _) hn
  have hi := R.le_trans (abs_im_le _) hn
  have er : R.Eqv (z.re + (w + -z).re) w.re := RE.eqvQ [z.re, w.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) (by decide +kernel)
  have ei : R.Eqv (z.im + (w + -z).im) w.im := RE.eqvQ [z.im, w.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) (by decide +kernel)
  exact ⟨⟨grow_lo hz.1.1 hr er, grow_hi hz.1.2 hr er⟩, ⟨grow_lo hz.2.1 hi ei, grow_hi hz.2.2 hi ei⟩⟩

theorem grow_abs {x : Q} {M : Nat} (h : Q.Le (Q.abs x) (qn M)) :
    Q.Le (Q.abs (x + -invSucc 15)) (qn (M + 1)) ∧ Q.Le (Q.abs (x + invSucc 15)) (qn (M + 1)) := by
  have h1 : Q.Le (invSucc 15) (qn 1) := by decide
  have hn : Q.Le (Q.abs (-invSucc 15)) (qn 1) := Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (Q.abs (invSucc 15)) (invSucc 15))) h1)
  have hp : Q.Le (Q.abs (invSucc 15)) (qn 1) := Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (Q.abs (invSucc 15)) (invSucc 15))) h1
  exact ⟨Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add h hn) (Q.le_of_eqv (mq_addQ M 1))),
    Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add h hp) (Q.le_of_eqv (mq_addQ M 1)))⟩

theorem grow_bd {r : Rct} {M : Nat} (hM : r.Bd M) : (rGrow r).Bd (M + 1) :=
  ⟨(grow_abs hM.x1).1, (grow_abs hM.x2).2, (grow_abs hM.y1).1, (grow_abs hM.y2).2⟩

/-- The twice-grown right half is in the Γ-strip domain. -/
theorem grow2_GD {r : Rct} {M : Nat} (hM : r.Bd M) (h4M : Q.Le (Q.abs (invSucc 3)) (qn M))
    (hx2 : Q.Lt (invSucc 3) r.x2) {w : C} (hw : (rGrow (rGrow (rHalf r hx2))).In w) :
    GD 7 (M + 1 + 1 + (M + 1 + 1)) w :=
  ⟨R.le_trans (R.ofQ_le (show Q.Le (invSucc 7) (invSucc 3 + -invSucc 15 + -invSucc 15) by decide)) hw.1.1,
    in_norm_le (grow_bd (grow_bd (rHalf_bd hM h4M hx2))) hw⟩

end C

end TDLean.PureReal
