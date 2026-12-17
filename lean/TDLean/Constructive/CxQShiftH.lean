/-
  TDLean.Constructive.CxQShiftH -- **W1116: the box part of the a-side, the residue at a rational `w₊`**
  (move 16, option B, step 2, T6 of route T, part 4).

  For a rational point `p = (x, y)` with `|x − 1/2|, |y| ≤ 1/64` put `s = 2p − 1/2` (`Cx.qks`), so `w₊ = 1/4 + s/2 = p`
  and `I = s − iz = −2(w − p)` on the line `Re w = 3/4`. On the box `B = [1/4, 3/4] × [−2, 2]`:
  * `F_n(w) = ¼·H(w)·(r/A)^{n+1} − ½·H(w)·(r/B)^{n+1}·J(w)^{−1}·(w − p)` (`Cx.qkF`, `H = ĝ·ξ′·kern(ξ)`,
    `A = 7/2 − 2w`, `B = 5/2 + 2w`, `J = B − r`) is holomorphic on `B` (`Cx.qkFH`);
  * the Cauchy integral formula at the rational point `p` (`Cx.rect_cif`): `∮ F_n·kern_p = 2πi F_n(p) = 2πi·¼H(p)`
    (`Cx.qk_Fp`: `r·A(p)^{−1} = 1`);
  * on the line, `F_n·kern_p = G·D_n` (`Cx.qk_line_pt`, `D_n` of W1115), on the other three sides
    `‖F_n·kern_p‖ ≤ 13B₀θ^{n+1}` (`Cx.qk_side`);
  * **`Cx.qk_box`**: `‖i·∫_{−2}^{2} G·D_n − 2πi·¼H(p)‖ ≤ 10·13B₀θ^{n+1}`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `θⁿ` in `Q` -/

/-- `θⁿ`, `θ = 41/44`. -/
def qkq : Nat → Q
  | 0 => 1
  | n + 1 => qkq n * qvθ

theorem qkq_nonneg : ∀ n, Q.Le 0 (qkq n)
  | 0 => by decide
  | n + 1 => Q.mul_nonneg (qkq_nonneg n) qvθ_nonneg

theorem qk_pwq : ∀ n, R.Eqv (R.pw (R.ofQ qvθ) n) (R.ofQ (qkq n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (qk_pwq n) (R.eqv_refl _)) (ofQ_mulE _ _)

/-! ## The rational point and `s` -/

/-- The point `p = (x, y)` near `1/2`. -/
abbrev QkP (x y : Q) : Prop :=
  Q.Le (mq 31 * invSucc 63) x ∧ Q.Le x (mq 33 * invSucc 63) ∧ Q.Le (-invSucc 63) y ∧ Q.Le y (invSucc 63)

/-- `s = 2p − 1/2`. -/
abbrev qks (x y : Q) : Cx := ctr (x + x + -invSucc 1) (y + y)

theorem qk_re_lo {x y : Q} (hp : QkP x y) : R.Le (R.ofQ (mq 15 * invSucc 31)) (qks x y).re :=
  R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add (Q.add_le_add hp.1 hp.1) (Q.le_refl _)))

theorem qk_re_hi {x y : Q} (hp : QkP x y) : R.Le (qks x y).re (R.ofQ (mq 17 * invSucc 31)) :=
  R.ofQ_le (Q.le_trans (Q.add_le_add (Q.add_le_add hp.2.1 hp.2.1) (Q.le_refl _)) (by decide))

theorem qk_s0 {x y : Q} (hp : QkP x y) : R.Le (R.ofQ 0) (qks x y).re :=
  R.le_trans (R.ofQ_le (by decide)) (qk_re_lo hp)

theorem qk_s1 {x y : Q} (hp : QkP x y) : R.Le (qks x y).re (R.ofQ (mq 3 * invSucc 3)) :=
  R.le_trans (qk_re_hi hp) (R.ofQ_le (by decide))

macro "qk_ring" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
  mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
  show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl,
  show (3 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; push_cast; iring))

theorem qk_absq {q a b c : Q} (h1 : Q.Le a q) (h2 : Q.Le q b) (hb : Q.Le b c) (ha : Q.Le (-c) a) :
    R.Le (R.abs (R.ofQ q)) (R.ofQ c) :=
  R.abs_le_of_both (R.ofQ_le (Q.le_trans h2 hb)) (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (qy_neg_le (R.ofQ_le ha)))

theorem qk_q_lo {x y : Q} (hp : QkP x y) : Q.Le (mq 15 * invSucc 31) (x + x + -invSucc 1) :=
  Q.le_trans (by decide) (Q.add_le_add (Q.add_le_add hp.1 hp.1) (Q.le_refl _))

theorem qk_q_hi {x y : Q} (hp : QkP x y) : Q.Le (x + x + -invSucc 1) (mq 17 * invSucc 31) :=
  Q.le_trans (Q.add_le_add (Q.add_le_add hp.2.1 hp.2.1) (Q.le_refl _)) (by decide)

theorem qk_yy_lo {x y : Q} (hp : QkP x y) : Q.Le (-invSucc 31) (y + y) :=
  Q.le_trans (by decide) (Q.add_le_add hp.2.2.1 hp.2.2.1)

theorem qk_yy_hi {x y : Q} (hp : QkP x y) : Q.Le (y + y) (invSucc 31) :=
  Q.le_trans (Q.add_le_add hp.2.2.2 hp.2.2.2) (by decide)

/-- `‖s‖ ≤ 1`. -/
theorem qk_S {x y : Q} (hp : QkP x y) : R.Le (norm (qks x y)) (R.ofQ (mq 1)) := by
  show R.Le (R.abs (R.ofQ (x + x + -invSucc 1)) + R.abs (R.ofQ (y + y))) (R.ofQ (mq 1))
  refine R.le_trans (R.add_le_add (qk_absq (qk_q_lo hp) (qk_q_hi hp) (Q.le_refl _) (by decide))
    (qk_absq (qk_yy_lo hp) (qk_yy_hi hp) (Q.le_refl _) (by decide))) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 17 * invSucc 31)) (.const (invSucc 31)))
    (e2 := .const (mq 17 * invSucc 31 + invSucc 31)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.ofQ_le (by decide))

theorem qk_sub_abs (c X : Q) : R.Eqv (R.abs (R.ofQ c + -R.ofQ X)) (R.abs (R.ofQ (c + -X))) :=
  R.abs_respects (RE.eqv [] (e1 := .add (.const c) (.neg (.const X))) (e2 := .const (c + -X)) fun v => by
    simp only [RE.ev]; exact Q.eqv_refl _)

/-- **`‖3 − s‖ ≤ 41/16`.** -/
theorem qk_r {x y : Q} (hp : QkP x y) : R.Le (norm (qxr (qks x y))) (R.ofQ (mq 41 * invSucc 15)) := by
  show R.Le (R.abs (R.ofQ 3 + -R.ofQ (x + x + -invSucc 1)) + R.abs (R.ofQ 0 + -R.ofQ (y + y))) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (qk_sub_abs _ _)
    (qk_absq (Q.add_neg_le (qk_q_hi hp)) (Q.add_neg_le (qk_q_lo hp)) (Q.le_refl _) (by decide)))
    (R.le_of_eqv_of_le (qk_sub_abs _ _) (qk_absq (c := invSucc 31) (Q.add_neg_le (qk_yy_hi hp))
      (Q.add_neg_le (qk_yy_lo hp)) (by decide) (by decide)))) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (3 + -(mq 15 * invSucc 31))) (.const (invSucc 31)))
    (e2 := .const (3 + -(mq 15 * invSucc 31) + invSucc 31)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.ofQ_le (by decide))

theorem qk_r' {x y : Q} (hp : QkP x y) : R.Le (norm (qxr (qks x y))) (R.ofQ qvθ * R.ofQ (qxb 3)) :=
  R.le_trans (qk_r hp) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 41 * invSucc 15)) (e2 := .mul (.const qvθ) (.const (qxb 3)))
    fun v => by simp only [RE.ev]; decide))

/-- `‖3 − s‖ ≥ 1`. -/
theorem qk_r1 {x y : Q} (hp : QkP x y) : R.Le (R.ofQ (invSucc 0)) (norm (qxr (qks x y))) :=
  R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 0) (3 + -(mq 17 * invSucc 31))) (Q.add_neg_le (qk_q_hi hp))))
    (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (3 + -(x + x + -invSucc 1)))
      (e2 := .add (.const 3) (.neg (.const (x + x + -invSucc 1)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
      (R.le_abs_self' _)) (Cx.abs_re_le _))

/-! ## The box functions -/

/-- `H(w) = ĝ(z(w))·ξ′(w)·kern(ξ(w))`. -/
abbrev qkH (m : Nat) (w : Cx) : Cx := adW S0.adm w * (Xid w * kern 0 0 m (Xi w))

abbrev qkPA (s : Cx) (n : Nat) (w : Cx) : Cx := qmpw (qxr s * kern 0 0 (3 + 1) (qyA w)) (n + 1)

abbrev qkPB (s : Cx) (n : Nat) (w : Cx) : Cx := qmpw (qxr s * kern 0 0 (3 + 1) (qyB w)) (n + 1)

abbrev qkJ (s w : Cx) : Cx := kern 0 0 (15 + 1) (qyB w + -qxr s)

/-- **`F_n(w) = ¼·H·(r/A)^{n+1} − ½·H·(r/B)^{n+1}·J^{−1}·(w − p)`.** -/
abbrev qkF (m : Nat) (s p : Cx) (n : Nat) (w : Cx) : Cx :=
  ofR (R.ofQ (invSucc 3)) * (qkH m w * qkPA s n w) +
    ofR (R.ofQ (-invSucc 1)) * ((qkH m w * qkPB s n w) * (qkJ s w * (w + -p)))

/-- `‖5/2 + 2w − (3 − s)‖ ≥ 1/4` on the box for `Re s ≥ 15/32`. -/
theorem qk_lowJ {s : Cx} (hs : R.Le (R.ofQ (mq 15 * invSucc 31)) s.re) {w : Cx} (hw : qyR.In w) :
    R.Le (R.ofQ (invSucc 3)) (norm (qyB w + -qxr s)) := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))
  have e : R.Eqv (qyB w + -qxr s).re (R.ofQ (mq 2) * w.re + (R.ofQ (mq 2 + invSucc 1 + -3) + s.re)) :=
    RE.eqv [w.re, w.im, s.re]
      (e1 := .add (.add (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (mq 2 + invSucc 1)))
        (.neg (.add (.const 3) (.neg (.var 2)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.add (.const (mq 2 + invSucc 1 + -3)) (.var 2))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; qk_ring
  have h : R.Le (R.ofQ (mq 2) * R.ofQ (invSucc 3) + (R.ofQ (mq 2 + invSucc 1 + -3) + R.ofQ (mq 15 * invSucc 31)))
      (R.ofQ (mq 2) * w.re + (R.ofQ (mq 2 + invSucc 1 + -3) + s.re)) :=
    R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hw.1.1) (R.add_le_add (R.le_refl _) hs)
  refine R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3)
      (mq 2 * invSucc 3 + ((mq 2 + invSucc 1 + -3) + mq 15 * invSucc 31))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2 * invSucc 3 + ((mq 2 + invSucc 1 + -3) + mq 15 * invSucc 31)))
      (e2 := .add (.mul (.const (mq 2)) (.const (invSucc 3))) (.add (.const (mq 2 + invSucc 1 + -3))
        (.const (mq 15 * invSucc 31)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)))
    (R.le_trans h (R.le_of_eqv (R.eqv_symm e)))

theorem qk_lowJb {x y : Q} (hp : QkP x y) : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc 3)) (norm (qyB z + -qxr (qks x y))) :=
  fun _ hz => qk_lowJ (qk_re_lo hp) hz

/-- **`F_n` is holomorphic on the box.** -/
def qkFH {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (s p : Cx)
    (hJ : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc 3)) (norm (qyB z + -qxr s))) (n : Nat) :
    (G : Cx → Cx) ×' HoloR qyR (qkF (2 * (2 * c + 1) + 1 + 1) s p n) G :=
  have hA := ((qyAffE (ofR (R.ofQ (-mq 2))) (ofR (R.ofQ (mq 3 + invSucc 1))) (qy_nq _) (qy_nq _)).holo qyR_bd).qykinv
    (c := 0) (E' := 3) (by decide) (fun z hz => qy_lowA hz)
  have hB := ((qyAffE (ofR (R.ofQ (mq 2))) (ofR (R.ofQ (mq 2 + invSucc 1))) (qy_nq _) (qy_nq _)).holo qyR_bd).qykinv
    (c := 0) (E' := 3) (by decide) (fun z hz => qy_lowB hz)
  have hPA := ((HoloR.qycst (qxr s) (norm_le_cxM _)).mul hA).qypw (n + 1)
  have hPB := ((HoloR.qycst (qxr s) (norm_le_cxM _)).mul hB).qypw (n + 1)
  have hJ' := (((qyAffE (ofR (R.ofQ (mq 2))) (ofR (R.ofQ (mq 2 + invSucc 1))) (qy_nq _) (qy_nq _)).holo qyR_bd).qyadd
    (HoloR.qycst (-qxr s) (norm_le_cxM _))).qykinv (c := 3) (E' := 15) (by decide) hJ
  have hW := (qyIdE.holo qyR_bd).qyadd (HoloR.qycst (-p) (norm_le_cxM _))
  ⟨_, ((HoloR.qycst (ofR (R.ofQ (invSucc 3))) (qy_nq _)).mul ((qwH0 hl).2.mul hPA.2)).qyadd
    ((HoloR.qycst (ofR (R.ofQ (-invSucc 1))) (qy_nq _)).mul (((qwH0 hl).2.mul hPB.2).mul (hJ'.mul hW)))⟩

/-! ## The rational point in the box -/

theorem qk_px {x y : Q} (hp : QkP x y) : Q.Le (Q.abs x) (mq 1) :=
  Q.abs_le_between (a := 0) (b := mq 1) (by decide) (by decide) (Q.le_trans (by decide) hp.1) (Q.le_trans hp.2.1 (by decide))

theorem qk_py {x y : Q} (hp : QkP x y) : Q.Le (Q.abs y) (mq 1) :=
  Q.abs_le_between (a := -mq 1) (b := mq 1) (by decide) (by decide) (Q.le_trans (by decide) hp.2.2.1)
    (Q.le_trans hp.2.2.2 (by decide))

theorem qk_absd {u : R} {a b x c : Q} (h1 : R.Le (R.ofQ a) u) (h2 : R.Le u (R.ofQ b)) (hq1 : Q.Le (b + -x) c)
    (hq2 : Q.Le (x + -a) c) : R.Le (R.abs (u + -R.ofQ x)) (R.ofQ c) := by
  refine R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const b) (.neg (.const x))) (e2 := .const (b + -x)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.ofQ_le hq1))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.add (.var 0) (.neg (.const x))))
    (e2 := .add (.const x) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const x) (.neg (.const a))) (e2 := .const (x + -a)) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le hq2)))

theorem qk_box_in {x y : Q} (hp : QkP x y) : ∀ z, qyR.In z → PBox x y 3 z := fun _ hz =>
  ⟨qk_absd hz.1.1 hz.1.2 (Q.le_trans (Q.add_neg_le (Q.le_trans (by decide : Q.Le 0 (mq 31 * invSucc 63)) hp.1))
      (by decide))
    (Q.le_trans (Q.add_le_add (Q.le_trans hp.2.1 (by decide : Q.Le (mq 33 * invSucc 63) 1)) (Q.le_refl _)) (by decide)),
   qk_absd hz.2.1 hz.2.2 (Q.le_trans (Q.add_neg_le hp.2.2.1) (by decide))
    (Q.le_trans (Q.add_le_add hp.2.2.2 (Q.le_refl _)) (by decide))⟩

theorem qk_hx1 {x y : Q} (hp : QkP x y) : Q.Lt qyR.x1 (x + -invSucc 4) :=
  Q.lt_of_lt_of_le (by decide : Q.Lt (invSucc 3) (mq 31 * invSucc 63 + -invSucc 4)) (Q.add_le_add hp.1 (Q.le_refl _))

theorem qk_hx2 {x y : Q} (hp : QkP x y) : Q.Lt (x + invSucc 4) qyR.x2 :=
  Q.lt_of_le_of_lt (Q.add_le_add hp.2.1 (Q.le_refl _)) (by decide : Q.Lt (mq 33 * invSucc 63 + invSucc 4) (mq 3 * invSucc 3))

theorem qk_hy1 {x y : Q} (hp : QkP x y) : Q.Lt qyR.y1 (y + -invSucc 4) :=
  Q.lt_of_lt_of_le (by decide : Q.Lt (-mq 2) (-invSucc 63 + -invSucc 4)) (Q.add_le_add hp.2.2.1 (Q.le_refl _))

theorem qk_hy2 {x y : Q} (hp : QkP x y) : Q.Lt (y + invSucc 4) qyR.y2 :=
  Q.lt_of_le_of_lt (Q.add_le_add hp.2.2.2 (Q.le_refl _)) (by decide : Q.Lt (invSucc 63 + invSucc 4) (mq 2))

theorem qk_ge_abs {c x d : Q} (h : Q.Le d (c + -x)) : R.Le (R.ofQ d) (R.abs (R.ofQ c + -R.ofQ x)) :=
  R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c + -x)) (e2 := .add (.const c) (.neg (.const x)))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_abs_self' _))

theorem qk_ge_abs' {c x d : Q} (h : Q.Le d (x + -c)) : R.Le (R.ofQ d) (R.abs (R.ofQ c + -R.ofQ x)) :=
  R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (x + -c))
    (e2 := .neg (.add (.const c) (.neg (.const x)))) fun v => by simp only [RE.ev]; qk_ring)) (R.neg_le_abs _))

theorem qk_far_bot {x y : Q} (hP : QkP x y) (t : R) : Far x y 4 (hp qyR.y1 qyR.x1 qyR.x2 t) :=
  Or.inr (qk_ge_abs' (Q.le_trans (by decide : Q.Le (invSucc 4) (-invSucc 63 + -(-mq 2))) (Q.add_le_add hP.2.2.1 (Q.le_refl _))))

theorem qk_far_top {x y : Q} (hP : QkP x y) (t : R) : Far x y 4 (hp qyR.y2 qyR.x1 qyR.x2 t) :=
  Or.inr (qk_ge_abs (Q.le_trans (by decide : Q.Le (invSucc 4) (mq 2 + -invSucc 63)) (Q.add_neg_le hP.2.2.2)))

theorem qk_far_lft {x y : Q} (hp : QkP x y) (t : R) : Far x y 4 (vp qyR.x1 qyR.y1 qyR.y2 t) :=
  Or.inl (qk_ge_abs' (Q.le_trans (by decide : Q.Le (invSucc 4) (mq 31 * invSucc 63 + -invSucc 3)) (Q.add_le_add hp.1 (Q.le_refl _))))

theorem qk_far_rgt {x y : Q} (hp : QkP x y) (t : R) : Far x y 4 (rE t) :=
  Or.inl (qk_ge_abs (Q.le_trans (by decide : Q.Le (invSucc 4) (invSucc 3 + invSucc 1 + -(mq 33 * invSucc 63))) (Q.add_neg_le hp.2.1)))

/-! ## The line, the value at `p`, the sides -/

/-- `7/2 − 2w − (3 − s) = −2(w − p)`. -/
theorem qk_Aw (w : Cx) (x y : Q) : Eqv (qyA w + -qxr (qks x y)) (ofR (R.ofQ (-mq 2)) * (w + -ctr x y)) :=
  ⟨RE.eqv [w.re, w.im]
    (e1 := .add (.add (.add (.mul (.const (-mq 2)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (mq 3 + invSucc 1)))
      (.neg (.add (.const 3) (.neg (.const (x + x + -invSucc 1))))))
    (e2 := .add (.mul (.const (-mq 2)) (.add (.var 0) (.neg (.const x)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y))))))
    fun v => by simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; qk_ring,
   RE.eqv [w.re, w.im]
    (e1 := .add (.add (.add (.mul (.const (-mq 2)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
      (.neg (.add (.const 0) (.neg (.const (y + y))))))
    (e2 := .add (.mul (.const (-mq 2)) (.add (.var 1) (.neg (.const y)))) (.mul (.const 0) (.add (.var 0) (.neg (.const x)))))
    fun v => by simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; qk_ring⟩

theorem qk_inv_half {Iv iI D kp : Cx} (hI : Eqv (Iv * iI) (ofR (R.ofQ 1))) (hIv : Eqv Iv (ofR (R.ofQ (-mq 2)) * D))
    (hD : Eqv (D * kp) (ofR (R.ofQ 1))) : Eqv iI (ofR (R.ofQ (-invSucc 1)) * kp) := by
  refine eqv_trans (eqv_symm (mul_one_eqv iI)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hD)) ?_)
  refine eqv_trans (CE.eqv [iI, D, kp] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.const (-invSucc 1)) (.var 2)) (.mul (.mul (.const (-mq 2)) (.var 1)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm hIv) (eqv_refl _)) hI)) (mul_one_eqv _)

theorem qk_alg4 (Gt PA PB kJ kp : Cx) :
    Eqv (Gt * (ofR (R.ofQ (-invSucc 1)) * ((ofR (R.ofQ (-invSucc 1)) * kp) * PA + kJ * PB)))
      (ofR (R.ofQ (invSucc 3)) * ((Gt * PA) * kp) + ofR (R.ofQ (-invSucc 1)) * ((Gt * PB) * kJ)) :=
  CE.eqv [Gt, PA, PB, kJ, kp]
    (e1 := .mul (.var 0) (.mul (.const (-invSucc 1)) (.add (.mul (.mul (.const (-invSucc 1)) (.var 4)) (.var 1))
      (.mul (.var 3) (.var 2)))))
    (e2 := .add (.mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.var 1)) (.var 4)))
      (.mul (.const (-invSucc 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))))
    (fun v => by cering) (fun v => by cering)

/-- **On the line**: `F_n(3/4 + it)·kern_p(3/4 + it) = G(t)·D_n(t)` for `|t| ≤ 2`. -/
theorem qk_line_pt {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q} (hp : QkP x y)
    {t : R} (h1 : R.Le (R.ofQ (-mq 2)) t) (h2 : R.Le t (R.ofQ (mq 2))) (n : Nat) :
    Eqv (qkF (2 * (2 * c + 1) + 1 + 1) (qks x y) (ctr x y) n (rE t) * kern x y (4 + 1) (rE t))
      (gedgeF S0.adm t * qvD (qks x y) n t) := by
  have hw := qz_rE_in h1 h2
  have hDk : Eqv ((rE t + -ctr x y) * kern x y (4 + 1) (rE t)) (ofR (R.ofQ 1)) :=
    kern_mul (far_dsq (Nat.le_refl 4) (qk_far_rgt hp t))
  have eH : Eqv (qkH (2 * (2 * c + 1) + 1 + 1) (rE t)) (gedgeF S0.adm t) :=
    mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) (hl _ hw))) (xi_split t _))
  have ePA : Eqv (qkPA (qks x y) n (rE t)) (qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmA (qsZ t))) (n + 1)) :=
    qmpw_resp (mul_respects (eqv_refl _) (kern_respects 0 0 _ (eqv_symm (qz_A (rE t))))) _
  have ePB : Eqv (qkPB (qks x y) n (rE t)) (qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmB (qsZ t))) (n + 1)) :=
    qmpw_resp (mul_respects (eqv_refl _) (kern_respects 0 0 _ (eqv_symm (qz_B (rE t))))) _
  have eJ : Eqv (qkJ (qks x y) (rE t)) (kern 0 0 (15 + 1) (qvJ (qks x y) t)) :=
    kern_respects 0 0 _ (add_respects (eqv_symm (qz_B (rE t))) (eqv_refl _))
  have eIv : Eqv (qvI (qks x y) t) (ofR (R.ofQ (-mq 2)) * (rE t + -ctr x y)) :=
    eqv_trans (add_respects (qz_A (rE t)) (eqv_refl _)) (qk_Aw (rE t) x y)
  have eI := qk_inv_half (qv_kI (qk_s1 hp) t) eIv hDk
  refine eqv_trans (CE.eqv [qkH (2 * (2 * c + 1) + 1 + 1) (rE t), qkPA (qks x y) n (rE t), qkPB (qks x y) n (rE t),
      qkJ (qks x y) (rE t), rE t + -ctr x y, kern x y (4 + 1) (rE t)]
    (e1 := .mul (.add (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 1)))
      (.mul (.const (-invSucc 1)) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 4))))) (.var 5))
    (e2 := .add (.mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.var 1)) (.var 5)))
      (.mul (.const (-invSucc 1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.var 4) (.var 5)))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) hDk)
    (mul_one_eqv _)))) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_respects (mul_respects eH ePA) (eqv_refl _)))
    (mul_respects (eqv_refl _) (mul_respects (mul_respects eH ePB) eJ))) ?_
  show Eqv _ (gedgeF S0.adm t * (ofR (R.ofQ (-invSucc 1)) * (kern 0 0 (15 + 1) (qvI (qks x y) t) *
    qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmA (qsZ t))) (n + 1) + kern 0 0 (15 + 1) (qvJ (qks x y) t) *
    qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmB (qsZ t))) (n + 1))))
  generalize gedgeF S0.adm t = Gt
  generalize kern 0 0 (15 + 1) (qvI (qks x y) t) = kI at eI ⊢
  generalize kern x y (4 + 1) (rE t) = kp at eI ⊢
  generalize kern 0 0 (15 + 1) (qvJ (qks x y) t) = kJ
  generalize qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmA (qsZ t))) (n + 1) = PA
  generalize qmpw (qxr (qks x y) * kern 0 0 (3 + 1) (qmB (qsZ t))) (n + 1) = PB
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects
    (mul_respects eI (eqv_refl _)) (eqv_refl _)))) ?_)
  exact qk_alg4 _ _ _ _ _

/-- **The value at `p`**: `F_n(p) = ¼·H(p)`. -/
theorem qk_Fp (m : Nat) {x y : Q} (hp : QkP x y) (n : Nat) :
    Eqv (qkF m (qks x y) (ctr x y) n (ctr x y)) (ofR (R.ofQ (invSucc 3)) * qkH m (ctr x y)) := by
  have z0 : Eqv (ctr x y + -ctr x y) (ofR (R.ofQ 0)) :=
    CE.eqv [ctr x y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  have eA : Eqv (qyA (ctr x y)) (qxr (qks x y)) := by
    have h := eqv_trans (qk_Aw (ctr x y) x y) (eqv_trans (mul_respects (eqv_refl _) z0) (fc6 _))
    refine eqv_trans (CE.eqv [qyA (ctr x y), qxr (qks x y)] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (add_respects h (eqv_refl _)) (CE.eqv [qxr (qks x y)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
  have e1 : Eqv (qkPA (qks x y) n (ctr x y)) (ofR (R.ofQ 1)) :=
    eqv_trans (qmpw_resp (eqv_trans (mul_respects (eqv_refl _) (kern_respects 0 0 _ eA)) (qz_kinv (qk_r1 hp))) _)
      (qz_pw_one _)
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) z0) (fc6 _))))) ?_
  exact CE.eqv [qkH m (ctr x y), qkH m (ctr x y) * qkPB (qks x y) n (ctr x y)]
    (e1 := .add (.mul (.const (invSucc 3)) (.mul (.var 0) (.const 1))) (.mul (.const (-invSucc 1)) (.mul (.var 1) (.const 0))))
    (e2 := .mul (.const (invSucc 3)) (.var 0)) (fun v => by cering) (fun v => by cering)

theorem qk_n14 : R.Le (norm (ofR (R.ofQ (invSucc 3)))) (R.ofQ (invSucc 3)) :=
  R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const (invSucc 3)))
    (e2 := .const (invSucc 3)) fun v => by simp only [RE.ev]; decide))

/-- **On the other sides**: `‖F_n·kern_p‖ ≤ 13B₀θ^{n+1}`. -/
theorem qk_side {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q} (hp : QkP x y)
    {z : Cx} (hz : qyR.In z) (hf : Far x y 4 z) (hA : R.Le (R.ofQ (mq 9)) (normSq (qyA z)))
    (hB : R.Le (R.ofQ (mq 9)) (normSq (qyB z))) (n : Nat) :
    R.Le (norm (qkF (2 * (2 * c + 1) + 1 + 1) (qks x y) (ctr x y) n z * kern x y (4 + 1) z))
      (R.ofQ (mq (13 * (qwH0 hl).2.B) * qkq (n + 1))) := by
  have hDk : Eqv ((z + -ctr x y) * kern x y (4 + 1) z) (ofR (R.ofQ 1)) := kern_mul (far_dsq (Nat.le_refl 4) hf)
  have bK : R.Le (norm (kern x y (4 + 1) z)) (R.ofQ (mq (2 * (4 + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (kern_eq_inv (far_dsq (Nat.le_refl 4) hf) ⟨4, far_norm hf⟩)) (norm_inv_le _ _)
  have bH := (qwH0 hl).2.bF z hz
  have bA : R.Le (norm (qkPA (qks x y) n z)) (R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) :=
    R.le_trans (qv_pw_bd (qk_r hp) (qy_lowA hz) hA (n + 1)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (qk_pwq _)))
  have bB : R.Le (norm (qkPB (qks x y) n z)) (R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) :=
    R.le_trans (qv_pw_bd (qk_r hp) (qy_lowB hz) hB (n + 1)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (qk_pwq _)))
  have bJ : R.Le (norm (qkJ (qks x y) z)) (R.ofQ (mq (2 * (3 + 1)))) :=
    qy_kbd (c := 3) (E' := 15) (by decide) (qk_lowJ (qk_re_lo hp) hz)
  have b1 : R.Le (norm ((z + -ctr x y) * kern x y (4 + 1) z)) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (norm_respects hDk) (qy_nq 1)
  have hq := qkq_nonneg (n + 1)
  have p2 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) := R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le hq)
  have pB0 : R.Le (R.ofQ 0) (R.ofQ (mq (qwH0 hl).2.B)) := R.ofQ_le (ofInt_nonneg _)
  have t1 : R.Le (norm (ofR (R.ofQ (invSucc 3)) * ((qkH (2 * (2 * c + 1) + 1 + 1) z * qkPA (qks x y) n z) * kern x y (4 + 1) z)))
      (R.ofQ (invSucc 3) * ((R.ofQ (mq (qwH0 hl).2.B) * (R.ofQ (mq 2) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (2 * (4 + 1))))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 qk_n14 (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 bH bA pB0 (norm_nonneg _))) bK (R.mul_nonneg pB0 p2) (norm_nonneg _))) (R.ofQ_le (invSucc_nonneg 3))
      (norm_nonneg _))
  have t2 : R.Le (norm (ofR (R.ofQ (-invSucc 1)) * (((qkH (2 * (2 * c + 1) + 1 + 1) z * qkPB (qks x y) n z) *
      qkJ (qks x y) z) * ((z + -ctr x y) * kern x y (4 + 1) z))))
      (R.ofQ (invSucc 1) * (((R.ofQ (mq (qwH0 hl).2.B) * (R.ofQ (mq 2) * R.ofQ (qkq (n + 1)))) *
        R.ofQ (mq (2 * (3 + 1)))) * R.ofQ (mq 1))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 qv_half_neg (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 bH bB pB0 (norm_nonneg _))) bJ (R.mul_nonneg pB0 p2) (norm_nonneg _)))
      b1 (R.mul_nonneg (R.mul_nonneg pB0 p2) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))) (R.ofQ_le (invSucc_nonneg 1))
      (norm_nonneg _))
  have e : Eqv (qkF (2 * (2 * c + 1) + 1 + 1) (qks x y) (ctr x y) n z * kern x y (4 + 1) z)
      (ofR (R.ofQ (invSucc 3)) * ((qkH (2 * (2 * c + 1) + 1 + 1) z * qkPA (qks x y) n z) * kern x y (4 + 1) z) +
        ofR (R.ofQ (-invSucc 1)) * (((qkH (2 * (2 * c + 1) + 1 + 1) z * qkPB (qks x y) n z) * qkJ (qks x y) z) *
          ((z + -ctr x y) * kern x y (4 + 1) z))) :=
    CE.eqv [qkH (2 * (2 * c + 1) + 1 + 1) z, qkPA (qks x y) n z, qkPB (qks x y) n z, qkJ (qks x y) z, z + -ctr x y,
        kern x y (4 + 1) z]
      (e1 := .mul (.add (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 1)))
        (.mul (.const (-invSucc 1)) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 4))))) (.var 5))
      (e2 := .add (.mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.var 1)) (.var 5)))
        (.mul (.const (-invSucc 1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.var 4) (.var 5)))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add t1 t2)
    (R.le_of_eqv ?_)))
  generalize (qwH0 hl).2.B = B
  generalize qkq (n + 1) = q
  exact RE.eqv [] (e1 := .add (.mul (.const (invSucc 3)) (.mul (.mul (.const (mq B)) (.mul (.const (mq 2)) (.const q)))
      (.const (mq (2 * (4 + 1)))))) (.mul (.const (invSucc 1)) (.mul (.mul (.mul (.const (mq B)) (.mul (.const (mq 2))
      (.const q))) (.const (mq (2 * (3 + 1))))) (.const (mq 1)))))
    (e2 := .const (mq (13 * B) * q)) fun v => by simp only [RE.ev]; qk_ring

theorem qk_four {B Rr T L V : Cx} (h : Eqv (B + Rr + -T + -L) V) {b t l : R}
    (hb : R.Le (norm B) b) (ht : R.Le (norm T) t) (hl : R.Le (norm L) l) : R.Le (norm (Rr + -V)) (b + t + l) := by
  have h' : Eqv (B + (Rr + -V) + -T + -L) (ofR (R.ofQ 0)) :=
    eqv_trans (CE.eqv [B, Rr, T, L, V] (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.neg (.var 4)))) (.neg (.var 2)))
        (.neg (.var 3))) (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))) (.neg (.var 4)))
      (fun v => by cering) (fun v => by cering))
      (eqv_trans (add_respects h (eqv_refl _)) (CE.eqv [V] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
        (fun v => by cering) (fun v => by cering)))
  exact qw_four h' hb ht hl

/-- **The box part**: `‖i·∫_{−2}^{2} G·D_n − 2πi·¼H(p)‖ ≤ 10·13B₀θ^{n+1}`. -/
theorem qk_box {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {c : Nat}
    (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q} (hp : QkP x y) (n : Nat) :
    R.Le (norm (cI * intI (fun t => gedgeF S0.adm t * qvD (qks x y) n t)
        ((qv_Dloc hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) n).2 (1 + 1)) (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1)) +
        -(c2pi * (ofR (R.ofQ (invSucc 3)) * qkH (2 * (2 * c + 1) + 1 + 1) (ctr x y)))))
      (R.ofQ (mq 10 * (mq (13 * (qwH0 hl).2.B) * qkq (n + 1)))) := by
  have H := (qkFH hl (qks x y) (ctr x y) (qk_lowJb hp) n).2
  have hbox := qk_box_in hp
  have hH := ucs_mul H.uF ((kern_ucs x y (4 + 1) 3).mono hbox) H.bF (fun z hz => kern_bd_box (hbox z hz))
  have hc := rect_cif H.eF H.uF H.der H.bF H.bF' (M := 2) (by decide) (C := 1) (qk_px hp) (qk_py hp) qyR (fun _ h => h)
    qyR_bd hbox (qk_hx1 hp) (qk_hx2 hp) (qk_hy1 hp) (qk_hy2 hp) hH
  unfold rint at hc
  have he : Q.Le 0 (mq (13 * (qwH0 hl).2.B) * qkq (n + 1)) := Q.mul_nonneg (ofInt_nonneg _) (qkq_nonneg _)
  have bB := intI_bound (hp_uci hH (Q.le_refl _) (Q.le_of_lt qyR.hy) 2) qyR_bd.x1 qyR_bd.x2 he
    (fun t _ => qk_side hl hp (hp_in qyR (Q.le_refl _) (Q.le_of_lt qyR.hy) t) (qk_far_bot hp t)
      (qw_im9 (R.eqv_refl _) (by decide)) (qw_im9 (R.eqv_refl _) (by decide)) n)
  have bT := intI_bound (hp_uci hH (Q.le_of_lt qyR.hy) (Q.le_refl _) 2) qyR_bd.x1 qyR_bd.x2 he
    (fun t _ => qk_side hl hp (hp_in qyR (Q.le_of_lt qyR.hy) (Q.le_refl _) t) (qk_far_top hp t)
      (qw_im9 (R.eqv_refl _) (by decide)) (qw_im9 (R.eqv_refl _) (by decide)) n)
  have bL := intI_bound (vp_uci hH (Q.le_refl _) (Q.le_of_lt qyR.hx) 2) qyR_bd.y1 qyR_bd.y2 he
    (fun t _ => R.le_trans (norm_mul_cI _) (qk_side hl hp (vp_in qyR (Q.le_refl _) (Q.le_of_lt qyR.hx) t) (qk_far_lft hp t)
      (qw_re9 (R.eqv_refl _) (by decide)) (qw_re9 (R.eqv_refl _) (by decide)) n))
  have hR := qk_four hc bB bT bL
  have hDl := qv_Dloc hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) n
  have hcong := intI_congr_on (vp_uci hH (Q.le_of_lt qyR.hx) (Q.le_refl _) 2)
    ((locuc_cmul cI (qv_Dloc hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) n).2) (1 + 1)) qyR_bd.y1 qyR_bd.y2
    (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1)) (by decide) (fun q hq1 hq2 => eqv_trans (mul_respects (eqv_trans
      (mul_respects (H.eF (qw_vp_rE hq1 hq2)) (kern_respects x y _ (qw_vp_rE hq1 hq2)))
      (qk_line_pt hl hp (R.ofQ_le hq1) (R.ofQ_le hq2) n)) (eqv_refl _))
      (CE.eqv [gedgeF S0.adm (R.ofQ q) * qvD (qks x y) n (R.ofQ q)] (e1 := .mul (.var 0) .ci) (e2 := .mul .ci (.var 0))
        (fun v => by cering) (fun v => by cering)))
  have hcm := intI_cmul cI ((qv_Dloc hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) n).2 (1 + 1))
    ((locuc_cmul cI (qv_Dloc hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) n).2) (1 + 1)) (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1))
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_symm (eqv_trans hcong hcm))
    (neg_respects (mul_respects (eqv_refl _) (eqv_symm (qk_Fp _ hp n))))))) (R.le_trans hR (qw_sum he (by decide) (by decide)))

end Cx

end TDLean.Constructive
