/-
  TDLean.PureReal.CHurwitz308 -- **H360: the Hurwitz dichotomy for a holomorphic function, with no axioms at all**
  (the parts of `TDLean.Constructive.CxHurwitz` that the zero certificates use): the Hurwitz data `C.HurM` (a Taylor
  model with its near roots, budgets and window), the start data `C.HurStart`, and **`C.hurwitz_zero`**: a near
  root of the model inside the window gives an exact zero of `F` (by a convergent sequence of boxes, each certified
  by the Rouché count).

  Guards: `TDLean/Audit/PureRealWave460.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHurBox308
import TDLean.PureReal.CSeries
import TDLean.PureReal.CFactor308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxHurwitz` -/

/-- The scales `S_{n+1} = 2S_n + 1`. -/
def Sc (S0 : Nat) : Nat → Nat
  | 0 => S0
  | n + 1 => 2 * Sc S0 n + 1

theorem Sc_ge (S0 : Nat) : ∀ n, n ≤ Sc S0 n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.succ_le_succ (Nat.le_trans (Sc_ge S0 n) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Nat.two_mul _).symm)))

/-- **A family of monic models** of `G` on the window `W`. -/
structure HurM (G : C → C) where
  d : Nat → Nat
  P : Nat → List C
  hlen : ∀ n, (P n).length = d n + 2
  hlead : ∀ n, Eqv (pcoef (P n) (d n + 1)) (ofR (R.ofQ 1))
  κ : Nat → Q
  κpos : ∀ n, Q.Lt 0 (κ n)
  κle : ∀ n, Q.Le (κ n) 1
  κk : Nat → Nat
  κlow : ∀ n, Q.Le (invSucc (κk n)) (κ n)
  E : Nat → Nat
  Edbl : ∀ n, 2 * E n + 1 ≤ E (n + 1)
  B : Nat
  Near : Nat → List C
  nearLen : ∀ n, (Near n).length ≤ B
  S0 : Nat
  W : Rct
  MW : Nat
  hMW : 1 ≤ MW
  wx1 : Q.Le (-(qn MW)) W.x1
  wx2 : Q.Le W.x2 (qn MW)
  wy1 : Q.Le (-(qn MW)) W.y1
  wy2 : Q.Le W.y2 (qn MW)
  ω : Nat → Nat
  hU : ∀ k x y, W.In x → W.In y → R.Le (n1 (x + -y)) (R.ofQ (invSucc (ω k))) →
    R.Le (n1 (G x + -G y)) (R.ofQ (invSucc k))
  hmod : ∀ n x, W.In x → R.Le (n1 (G x + -(ofR (R.ofQ (κ n)) * peval (P n) x))) (R.ofQ (invSucc (E n)))
  hgood : ∀ n x, W.In x → (∀ a, a ∈ Near n → R.Le (R.ofQ (invSucc (4 * Sc S0 n + 3))) (n1 (x + -a))) →
    R.Le (R.ofQ (qn 2 * invSucc (E n))) (n1 (ofR (R.ofQ (κ n)) * peval (P n) x))

variable {G : C → C} (H : HurM G)

/-- The drift allowance `(4B+6)(1/(S₀+1) − 1/(S_n+1))`. -/
abbrev hD (n : Nat) : Q := qn (4 * H.B + 6) * (invSucc H.S0 + -invSucc (Sc H.S0 n))

/-- The start: a root `a₀` of `P 0` with `a₀ ± (4B+6)/(S₀+1)` inside `W`. -/
structure HurStart (a0 : C) : Prop where
  mem : a0 ∈ (pfactor (H.d 0 + 1) (H.P 0) (H.hlen 0) (H.hlead 0)).1
  x1 : R.Le (R.ofQ H.W.x1) (a0.re + -R.ofQ (qn (4 * H.B + 6) * invSucc H.S0))
  x2 : R.Le (a0.re + R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) (R.ofQ H.W.x2)
  y1 : R.Le (R.ofQ H.W.y1) (a0.im + -R.ofQ (qn (4 * H.B + 6) * invSucc H.S0))
  y2 : R.Le (a0.im + R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) (R.ofQ H.W.y2)

/-- The invariant at stage `n`: a root of `P n`, drifted at most `hD n` from `a₀`. -/
def HInv (a0 : C) (n : Nat) (a : C) : Prop :=
  a ∈ (pfactor (H.d n + 1) (H.P n) (H.hlen n) (H.hlead n)).1 ∧
  R.Le (R.abs (a.re + -a0.re)) (R.ofQ (hD H n)) ∧ R.Le (R.abs (a.im + -a0.im)) (R.ofQ (hD H n))

/-- The box at stage `n` around `a`. -/
abbrev hb (n : Nat) (a : C) : Rct := hbox H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a

theorem lo_absR {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le (y + -R.ofQ c) x :=
  R.le_trans (R.add_le_add (R.le_refl y) (R.neg_le_neg (R.le_trans (R.neg_le_abs _) h)))
    (R.le_of_eqv (RE.eqvQ [x, y] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0)
      (by decide +kernel)))

theorem hi_absR {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le x (y + R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    (by decide +kernel))) (R.add_le_add (R.le_refl y) (R.le_trans (R.le_abs_self' _) h))

theorem qneg_nonpos {q : Q} (h : Q.Le 0 q) : Q.Le (-q) 0 :=
  Q.le_of_le_of_eqv (qneg_mono h) (show Q.Eqv (-0) 0 by decide)

/-- `hD n + (2B+3)/(S_n+1) ≤ (4B+6)/(S₀+1)`. -/
theorem hD_room (n : Nat) : Q.Le (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)) (qn (4 * H.B + 6) * invSucc H.S0) :=
  Q.le_of_eqv_of_le (a := qn (4 * H.B + 6) * invSucc H.S0 + -(qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (by pring)
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (qneg_nonpos (qms_nonneg _ _))) (by pring))

theorem hb_re {a0 a : C} {n : Nat} (hi : HInv H a0 n a) {z : C} (hz : (hb H n a).In z) :
    R.Le (a0.re + -R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) z.re ∧ R.Le z.re (a0.re + R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) := by
  have hs := (hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a hz).1
  have hr := R.ofQ_le (hD_room H n)
  have hm : R.Le (R.ofQ (qn (2 * H.B + 1 + 1) * invSucc (Sc H.S0 n))) (R.ofQ (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) :=
    R.ofQ_le (qms_le (Nat.le_succ _))
  constructor
  · refine R.le_trans ?_ (R.le_trans (R.add_le_add (lo_absR hi.2.1) (R.le_refl _)) hs.1)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv ?_)
    exact RE.eqv [a0.re] (e1 := .add (.var 0) (.neg (.const (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      (e2 := .add (.add (.var 0) (.neg (.const (hD H n)))) (.neg (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      fun vv => by show Q.Eqv ((vv 0) + (-(hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) (((vv 0) + (-(hD H n))) + (-(qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))); generalize vv 0 = v0; pring
  · refine R.le_trans hs.2 (R.le_trans (R.add_le_add (hi_absR hi.2.1) hm) ?_)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) hr)
    exact RE.eqv [a0.re] (e1 := .add (.add (.var 0) (.const (hD H n))) (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))))
      (e2 := .add (.var 0) (.const (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) fun vv => by show Q.Eqv (((vv 0) + (hD H n)) + (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) ((vv 0) + (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))); generalize vv 0 = v0; pring

theorem hb_im {a0 a : C} {n : Nat} (hi : HInv H a0 n a) {z : C} (hz : (hb H n a).In z) :
    R.Le (a0.im + -R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) z.im ∧ R.Le z.im (a0.im + R.ofQ (qn (4 * H.B + 6) * invSucc H.S0)) := by
  have hs := (hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a hz).2
  have hr := R.ofQ_le (hD_room H n)
  have hm : R.Le (R.ofQ (qn (2 * H.B + 1 + 1) * invSucc (Sc H.S0 n))) (R.ofQ (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) :=
    R.ofQ_le (qms_le (Nat.le_succ _))
  constructor
  · refine R.le_trans ?_ (R.le_trans (R.add_le_add (lo_absR hi.2.2) (R.le_refl _)) hs.1)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv ?_)
    exact RE.eqv [a0.im] (e1 := .add (.var 0) (.neg (.const (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      (e2 := .add (.add (.var 0) (.neg (.const (hD H n)))) (.neg (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      fun vv => by show Q.Eqv ((vv 0) + (-(hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) (((vv 0) + (-(hD H n))) + (-(qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))); generalize vv 0 = v0; pring
  · refine R.le_trans hs.2 (R.le_trans (R.add_le_add (hi_absR hi.2.2) hm) ?_)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) hr)
    exact RE.eqv [a0.im] (e1 := .add (.add (.var 0) (.const (hD H n))) (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))))
      (e2 := .add (.var 0) (.const (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) fun vv => by show Q.Eqv (((vv 0) + (hD H n)) + (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) ((vv 0) + (hD H n + qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))); generalize vv 0 = v0; pring

/-- **Every box lies in the window.** -/
theorem hb_win {a0 a : C} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) {z : C} (hz : (hb H n a).In z) :
    H.W.In z :=
  ⟨⟨R.le_trans hs.x1 (hb_re H hi hz).1, R.le_trans (hb_re H hi hz).2 hs.x2⟩,
   ⟨R.le_trans hs.y1 (hb_im H hi hz).1, R.le_trans (hb_im H hi hz).2 hs.y2⟩⟩

theorem qabs_le_of {q : Q} {M : Nat} (h1 : Q.Le (-(qn M)) q) (h2 : Q.Le q (qn M)) : Q.Le (Q.abs q) (qn M) := by
  refine R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv q))) (R.abs_le_of_both' (R.ofQ_le h2) ?_))
  refine R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .neg (.const (-(qn M)))) (e2 := .const (qn M)) fun _ => by dsimp only [RE.ev]; pring

/-- **The boxes have bounded corners.** -/
theorem hb_bd {a0 a : C} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) : (hb H n a).Bd H.MW := by
  have lx := Q.le_of_lt (hb H n a).hx
  have ly := Q.le_of_lt (hb H n a).hy
  have c11 := hb_win H hs hi (z := ⟨R.ofQ (hb H n a).x1, R.ofQ (hb H n a).y1⟩)
    ⟨⟨R.le_refl _, R.ofQ_le lx⟩, ⟨R.le_refl _, R.ofQ_le ly⟩⟩
  have c22 := hb_win H hs hi (z := ⟨R.ofQ (hb H n a).x2, R.ofQ (hb H n a).y2⟩)
    ⟨⟨R.ofQ_le lx, R.le_refl _⟩, ⟨R.ofQ_le ly, R.le_refl _⟩⟩
  exact ⟨qabs_le_of (Q.le_trans H.wx1 (R.le_of_ofQ_le c11.1.1)) (Q.le_trans (R.le_of_ofQ_le (R.le_trans (R.ofQ_le lx) c22.1.2)) H.wx2),
    qabs_le_of (Q.le_trans H.wx1 (R.le_of_ofQ_le (R.le_trans c11.1.1 (R.ofQ_le lx)))) (Q.le_trans (R.le_of_ofQ_le c22.1.2) H.wx2),
    qabs_le_of (Q.le_trans H.wy1 (R.le_of_ofQ_le c11.2.1)) (Q.le_trans (R.le_of_ofQ_le (R.le_trans (R.ofQ_le ly) c22.2.2)) H.wy2),
    qabs_le_of (Q.le_trans H.wy1 (R.le_of_ofQ_le (R.le_trans c11.2.1 (R.ofQ_le ly)))) (Q.le_trans (R.le_of_ofQ_le c22.2.2) H.wy2)⟩

theorem κnorm (n : Nat) : R.Le (n1 (ofR (R.ofQ (H.κ n)))) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.le_of_lt (H.κpos n))))))
    (R.ofQ_le (H.κle n))

theorem κ_low (n : Nat) : Q.Le (invSucc (H.κk n)) (H.κ n) := H.κlow n

def κapart (n : Nat) : Apart0 (ofR (R.ofQ (H.κ n))) :=
  ⟨H.κk n, R.le_trans (R.ofQ_le (κ_low H n)) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_ofR _)
    (R.abs_of_nonneg' (R.ofQ_le (Q.le_of_lt (H.κpos n)))))))⟩

theorem Egrow : ∀ n, n ≤ H.E n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Egrow n) (Nat.le_add_left _ _)))
      (Nat.le_trans (Nat.succ_le_succ (Nat.le_of_eq (Nat.two_mul _).symm)) (H.Edbl n))

theorem tri2 (A B G : C) : R.Le (n1 (A + -B)) (n1 (G + -A) + n1 (G + -B)) :=
  R.le_trans (R.le_of_eqv (n1_respects (sub_split_eqv A G B))) (R.le_trans (n1_add_le _ _)
    (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.eqv_symm (n1_neg _)) (n1_respects
      ⟨RE.eqvQ [A.re, G.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel),
       RE.eqvQ [A.im, G.im] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel)⟩)))
      (R.le_refl _)))

/-- At a good point: `‖κ_{n+1}P_{n+1} − κ_n P_n‖ + e_n/2 ≤ ‖κ_n P_n‖`. -/
theorem good_rou {n : Nat} {x : C} (hW : H.W.In x)
    (hf : ∀ a, a ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (n1 (x + -a))) :
    R.Le (n1 (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))) x + -peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x) +
      R.ofQ (invSucc (2 * H.E n + 1))) (n1 (peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x)) := by
  have h1 := H.hmod (n + 1) x hW
  have h0 := H.hmod n x hW
  have hmono : R.Le (R.ofQ (invSucc (H.E (n + 1)))) (R.ofQ (invSucc (2 * H.E n + 1))) := R.ofQ_le (Q.invSucc_anti (H.Edbl n))
  have hd : R.Le (n1 (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))) x + -peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x))
      (R.ofQ (invSucc (2 * H.E n + 1)) + R.ofQ (invSucc (H.E n))) :=
    R.le_trans (R.le_of_eqv (n1_respects (add_respects (peval_pscale _ _ x) (neg_respects (peval_pscale _ _ x)))))
      (R.le_trans (tri2 _ _ (G x)) (R.add_le_add (R.le_trans h1 hmono) h0))
  refine R.le_trans (R.add_le_add hd (R.le_refl _)) (R.le_trans ?_ (R.le_trans (H.hgood n x hW hf)
    (R.le_of_eqv (n1_respects (eqv_symm (peval_pscale _ _ x))))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc (2 * H.E n + 1))) (.const (invSucc (H.E n))))
    (.const (invSucc (2 * H.E n + 1)))) (e2 := .const (qn 2 * invSucc (H.E n))) fun vv => by show Q.Eqv (((invSucc (2 * H.E n + 1)) + (invSucc (H.E n))) + (invSucc (2 * H.E n + 1))) (qn 2 * invSucc (H.E n)); pring)

/-- The boundary of the box is good. -/
theorem hb_edges {a0 a : C} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) (t : R) :
    (H.W.In (hp (hb H n a).y1 (hb H n a).x1 (hb H n a).x2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (n1 (hp (hb H n a).y1 (hb H n a).x1 (hb H n a).x2 t + -w))) ∧
    (H.W.In (hp (hb H n a).y2 (hb H n a).x1 (hb H n a).x2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (n1 (hp (hb H n a).y2 (hb H n a).x1 (hb H n a).x2 t + -w))) ∧
    (H.W.In (vp (hb H n a).x1 (hb H n a).y1 (hb H n a).y2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (n1 (vp (hb H n a).x1 (hb H n a).y1 (hb H n a).y2 t + -w))) ∧
    (H.W.In (vp (hb H n a).x2 (hb H n a).y1 (hb H n a).y2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (n1 (vp (hb H n a).x2 (hb H n a).y1 (hb H n a).y2 t + -w))) := by
  have lx := Q.le_of_lt (hb H n a).hx
  have ly := Q.le_of_lt (hb H n a).hy
  exact ⟨⟨hb_win H hs hi (hp_in _ (Q.le_refl _) ly t), fun w hw => (hbox_edge _ _ _ _ a w hw t).1⟩,
    ⟨hb_win H hs hi (hp_in _ ly (Q.le_refl _) t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.1⟩,
    ⟨hb_win H hs hi (vp_in _ (Q.le_refl _) lx t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.2.1⟩,
    ⟨hb_win H hs hi (vp_in _ lx (Q.le_refl _) t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.2.2⟩⟩

theorem hb_rou {a0 a : C} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) :
    BdRou (hb H n a) (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))))
      (peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n))) (2 * H.E n + 1) := fun t =>
  have e := hb_edges H hs hi t
  ⟨good_rou H e.1.1 e.1.2, good_rou H e.2.1.1 e.2.1.2, good_rou H e.2.2.1.1 e.2.2.1.2, good_rou H e.2.2.2.1 e.2.2.2.2⟩

/-! ## The recursion -/

/-- **The next root** (data): the first root of `P_{n+1}` inside the box around `a`. -/
def hstep {a0 : C} (hs : HurStart H a0) (n : Nat) (a : C) (hi : HInv H a0 n a) : C :=
  insHead (poly_wind_lb (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1))
    (lowf_sc (κnorm H (n + 1)) (rou_lowF (hb_rou H hs hi)))).1.1

theorem hstep_len {a0 : C} (hs : HurStart H a0) (n : Nat) (a : C) (hi : HInv H a0 n a) :
    1 ≤ (poly_wind_lb (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1))
      (lowf_sc (κnorm H (n + 1)) (rou_lowF (hb_rou H hs hi)))).1.1.length := by
  rw [rouche_count_sc2 (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1)) (H.hlen n) (H.hlead n)
    (κapart H (n + 1)) (κnorm H (n + 1)) (κapart H n) (κnorm H n) (hb_rou H hs hi)]
  exact ins_pos (hb_bd H hs hi) H.hMW (H.hlen n) (H.hlead n) _ hi.1 (hbox_in _ _ _ _ a)

theorem hstep_mem {a0 : C} (hs : HurStart H a0) (n : Nat) (a : C) (hi : HInv H a0 n a) :
    hstep H hs n a hi ∈ (pfactor (H.d (n + 1) + 1) (H.P (n + 1)) (H.hlen (n + 1)) (H.hlead (n + 1))).1 ∧
      (hb H n a).In (hstep H hs n a hi) :=
  ins_mem _ _ _ _ _ (insHead_mem (hstep_len H hs n a hi))

theorem abs_win {x y : R} {c c' : Q} (h1 : R.Le (y + -R.ofQ c) x) (h2 : R.Le x (y + R.ofQ c')) (hc : Q.Le c' c) :
    R.Le (R.abs (x + -y)) (R.ofQ c) :=
  R.abs_le_of_both' (R.le_trans (R.add_le_add (R.le_trans h2 (R.add_le_add (R.le_refl _) (R.ofQ_le hc))) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [y]
      (e1 := .add (.add (.var 0) (.const c)) (.neg (.var 0)))
      (e2 := .const c)
      fun v => by dsimp only [RE.ev]; generalize v 0 = u; pring)))
    (R.le_trans (R.neg_le_neg (R.add_le_add h1 (R.le_refl _))) (R.le_of_eqv (RE.eqv [y]
      (e1 := .neg (.add (.add (.var 0) (.neg (.const c))) (.neg (.var 0))))
      (e2 := .const c)
      fun v => by dsimp only [RE.ev]; generalize v 0 = u; pring)))

theorem hstep_near {a0 : C} (hs : HurStart H a0) (n : Nat) (a : C) (hi : HInv H a0 n a) :
    R.Le (R.abs ((hstep H hs n a hi).re + -a.re)) (R.ofQ (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) ∧
    R.Le (R.abs ((hstep H hs n a hi).im + -a.im)) (R.ofQ (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) := by
  have hb := hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a (hstep_mem H hs n a hi).2
  exact ⟨abs_win hb.1.1 hb.1.2 (qms_le (Nat.le_succ _)), abs_win hb.2.1 hb.2.2 (qms_le (Nat.le_succ _))⟩

theorem hD_succ (n : Nat) : Q.Eqv (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n) (hD H (n + 1)) := by
  show Q.Eqv (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + qn (4 * H.B + 6) * (invSucc H.S0 + -invSucc (Sc H.S0 n)))
    (qn (4 * H.B + 6) * (invSucc H.S0 + -invSucc (2 * Sc H.S0 n + 1)))
  generalize Sc H.S0 n = X; pring

theorem abs_tri3 (x y z : R) : R.Le (R.abs (x + -z)) (R.abs (x + -y) + R.abs (y + -z)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [x, y, z] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel)))) (R.abs_add_le _ _)

theorem hstep_inv {a0 : C} (hs : HurStart H a0) (n : Nat) (a : C) (hi : HInv H a0 n a) :
    HInv H a0 (n + 1) (hstep H hs n a hi) := by
  have hn := hstep_near H hs n a hi
  have e := R.ofQ_eqv (hD_succ H n)
  exact ⟨(hstep_mem H hs n a hi).1,
    R.le_trans (abs_tri3 _ a.re _) (R.le_trans (R.add_le_add hn.1 hi.2.1) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .add (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (.const (hD H n)))
      (e2 := .const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n)) fun _ => Q.eqv_refl' _) e))),
    R.le_trans (abs_tri3 _ a.im _) (R.le_trans (R.add_le_add hn.2 hi.2.2) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .add (.const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (.const (hD H n)))
      (e2 := .const (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n)) fun _ => Q.eqv_refl' _) e)))⟩

theorem abs_self0 (x : R) {c : Q} (hc : Q.Le 0 c) : R.Le (R.abs (x + -x)) (R.ofQ c) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    (by decide +kernel))) (R.abs_of_nonneg' (R.le_refl _)))) (R.ofQ_le hc)

theorem hD0_nonneg : Q.Le 0 (hD H 0) := Q.le_of_le_of_eqv (Q.le_refl 0) (by show Q.Eqv 0 (qn (4 * H.B + 6) * (invSucc H.S0 + -invSucc H.S0)); pring)

theorem hinv0 {a0 : C} (hs : HurStart H a0) : HInv H a0 0 a0 :=
  ⟨hs.mem, abs_self0 _ (hD0_nonneg H), abs_self0 _ (hD0_nonneg H)⟩

/-- **The roots `a_n`**, with their invariants (data). -/
def hseq {a0 : C} (hs : HurStart H a0) : (n : Nat) → {a : C // HInv H a0 n a}
  | 0 => ⟨a0, hinv0 H hs⟩
  | n + 1 => ⟨hstep H hs n (hseq hs n).1 (hseq hs n).2, hstep_inv H hs n (hseq hs n).1 (hseq hs n).2⟩

/-! ## The limit -/

/-- **Telescoping**: `|Re a_{n+j} − Re a_n| ≤ (4B+6)(s_n − s_{n+j})`, likewise `Im`. -/
theorem tele {a0 : C} (hs : HurStart H a0) (n : Nat) : ∀ j,
    R.Le (R.abs ((hseq H hs (n + j)).1.re + -(hseq H hs n).1.re))
      (R.ofQ (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))) ∧
    R.Le (R.abs ((hseq H hs (n + j)).1.im + -(hseq H hs n).1.im))
      (R.ofQ (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j)))))
  | 0 => by
    have e : Q.Le 0 (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 n))) :=
      Q.le_of_le_of_eqv (Q.le_refl 0) (by generalize Sc H.S0 n = X; pring)
    exact ⟨abs_self0 _ e, abs_self0 _ e⟩
  | j + 1 => by
    have ih := tele hs n j
    have hn := hstep_near H hs (n + j) (hseq H hs (n + j)).1 (hseq H hs (n + j)).2
    have e : Q.Eqv (qn (2 * H.B + 2 + 1) * invSucc (Sc H.S0 (n + j)) +
        qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))
        (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + (j + 1))))) := by
      show Q.Eqv _ (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (2 * Sc H.S0 (n + j) + 1)))
      generalize Sc H.S0 (n + j) = X; generalize Sc H.S0 n = Y; pring
    exact ⟨R.le_trans (abs_tri3 _ (hseq H hs (n + j)).1.re _) (R.le_trans (R.add_le_add hn.1 ih.1)
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv e)))),
      R.le_trans (abs_tri3 _ (hseq H hs (n + j)).1.im _) (R.le_trans (R.add_le_add hn.2 ih.2)
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv e))))⟩

theorem tele_le (n j : Nat) : Q.Le (qn (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))
    (qn (4 * H.B + 6) * invSucc (Sc H.S0 n)) :=
  Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (a := qn (4 * H.B + 6) * invSucc (Sc H.S0 n) + -(qn (4 * H.B + 6) * invSucc (Sc H.S0 (n + j))))
    (by pring) (Q.add_le_add (Q.le_refl _) (qneg_nonpos (qms_nonneg _ _)))) (by pring)

/-- The modulus `μ k = 4(4B+6)(k+1)`. -/
abbrev hμ (k : Nat) : Nat := 4 * (4 * H.B + 6) * (k + 1)

theorem hμ_q (k : Nat) : Q.Le (qn (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) + qn (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) +
    (qn (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) + qn (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)))) (invSucc k) := by
  have h1 := Sc_ge H.S0 (hμ H k)
  generalize Sc H.S0 (hμ H k) = N at h1
  refine Q.le_of_eqv_of_le (a := qn (4 * (4 * H.B + 6)) * invSucc N) (by pring) ?_
  exact Q.ofNat_mul_invSucc_le (Nat.le_trans h1 (Nat.le_succ N))

theorem hseq_close {a0 : C} (hs : HurStart H a0) (k i j : Nat) (hi : hμ H k ≤ i) (hj : hμ H k ≤ j) :
    R.Le (n1 ((hseq H hs i).1 + -(hseq H hs j).1)) (R.ofQ (invSucc k)) := by
  obtain ⟨di, rfl⟩ : ∃ di, i = hμ H k + di := ⟨i - hμ H k, (TDLean.Factor.Pure.add_sub_of_le' hi).symm⟩
  obtain ⟨dj, rfl⟩ : ∃ dj, j = hμ H k + dj := ⟨j - hμ H k, (TDLean.Factor.Pure.add_sub_of_le' hj).symm⟩
  have ti := tele H hs (hμ H k) di
  have tj := tele H hs (hμ H k) dj
  have bi := R.ofQ_le (tele_le H (hμ H k) di)
  have bj := R.ofQ_le (tele_le H (hμ H k) dj)
  have hre := R.le_trans (abs_tri3 _ (hseq H hs (hμ H k)).1.re _) (R.add_le_add (R.le_trans ti.1 bi)
    (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (R.le_trans tj.1 bj)))
  have him := R.le_trans (abs_tri3 _ (hseq H hs (hμ H k)).1.im _) (R.add_le_add (R.le_trans ti.2 bi)
    (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (R.le_trans tj.2 bj)))
  refine R.le_trans (R.add_le_add hre him) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (hμ_q H k)))
  exact RE.eqv [] (e1 := .add (.add (.const _) (.const _)) (.add (.const _) (.const _))) (e2 := .const _) fun _ => Q.eqv_refl' _

/-- **The roots form a Cauchy sequence.** -/
def hcs {a0 : C} (hs : HurStart H a0) : CauchySeq := ⟨fun n => (hseq H hs n).1, hμ H, hseq_close H hs⟩

theorem hcs_zs {a0 : C} (hs : HurStart H a0) (n : Nat) : (hcs H hs).zs n = (hseq H hs n).1 := rfl

theorem re_le_lim (a z : C) : R.Le a.re (z.re + n1 (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [a.re, z.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (abs_re_le (a + -z))))

theorem lim_le_re (a z : C) : R.Le z.re (a.re + n1 (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [a.re, z.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_abs _) (abs_re_le (a + -z))))

theorem im_le_lim (a z : C) : R.Le a.im (z.im + n1 (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [a.im, z.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (abs_im_le (a + -z))))

theorem lim_le_im (a z : C) : R.Le z.im (a.im + n1 (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [a.im, z.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_abs _) (abs_im_le (a + -z))))

theorem two_k (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k)) (R.ofQ (qn 2 * invSucc k)) :=
  R.ofQ_eqv (by pring)

theorem hseq_win {a0 : C} (hs : HurStart H a0) (n : Nat) : H.W.In (hseq H hs n).1 :=
  hb_win H hs (hseq H hs n).2 (hbox_in _ _ _ _ _)

/-- **The limit lies in the window.** -/
theorem hlim_win {a0 : C} (hs : HurStart H a0) : H.W.In (hcs H hs).lim := by
  have near : ∀ k, R.Le (n1 ((hseq H hs (hμ H k)).1 + -(hcs H hs).lim)) (R.ofQ (qn 2 * invSucc k)) :=
    fun k => Eq.subst (motive := fun x => R.Le (n1 (x + -(hcs H hs).lim)) (R.ofQ (qn 2 * invSucc k))) (hcs_zs H hs (hμ H k))
      (R.le_trans (CauchySeq.lim_spec (hcs H hs) k (hμ H k) (Nat.le_refl (hμ H k))) (R.le_of_eqv (two_k k)))
  refine ⟨⟨R.le_of_le_add_small (c := 2) fun k => ?_, R.le_of_le_add_small (c := 2) fun k => ?_⟩,
    ⟨R.le_of_le_add_small (c := 2) fun k => ?_, R.le_of_le_add_small (c := 2) fun k => ?_⟩⟩
  · exact R.le_trans (hseq_win H hs (hμ H k)).1.1 (R.le_trans (re_le_lim _ _) (R.add_le_add (R.le_refl _) (near k)))
  · exact R.le_trans (lim_le_re _ _) (R.add_le_add (hseq_win H hs (hμ H k)).1.2 (near k))
  · exact R.le_trans (hseq_win H hs (hμ H k)).2.1 (R.le_trans (im_le_lim _ _) (R.add_le_add (R.le_refl _) (near k)))
  · exact R.le_trans (lim_le_im _ _) (R.add_le_add (hseq_win H hs (hμ H k)).2.2 (near k))

theorem norm_le_sub' (x y : C) : R.Le (n1 y) (n1 x + n1 (x + -y)) :=
  R.le_trans (R.le_of_eqv (n1_respects (show Eqv y (x + -(x + -y)) from
    ⟨RE.eqvQ [x.re, y.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel),
     RE.eqvQ [x.im, y.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel)⟩)))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (n1_neg _))))

/-- `‖G(a_n)‖ ≤ e_n` at a root of the model. -/
theorem G_root {n : Nat} {a : C} (hW : H.W.In a)
    (ha : a ∈ (pfactor (H.d n + 1) (H.P n) (H.hlen n) (H.hlead n)).1) :
    R.Le (n1 (G a)) (R.ofQ (invSucc (H.E n))) := by
  have h0 := pfactor_root (H.hlen n) (H.hlead n) ha
  have e : Eqv (G a + -(ofR (R.ofQ (H.κ n)) * peval (H.P n) a)) (G a) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects (eqv_refl _) h0) (mul_zero_eqv _))))
      ⟨RE.eqvQ [(G a).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel),
       RE.eqvQ [(G a).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)⟩
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (n1_respects e))) (H.hmod n a hW)

/-- **Hurwitz, constructively: the model roots converge to an exact zero of `G` in the window.** -/
theorem hurwitz_zero {a0 : C} (hs : HurStart H a0) : ∃ z, H.W.In z ∧ Eqv (G z) (ofR (R.ofQ 0)) := by
  refine ⟨(hcs H hs).lim, hlim_win H hs, eqv_zero_of_n1 (R.le_of_le_add_small (c := 2) fun k => ?_)⟩
  have hi := Eq.subst (motive := fun x => R.Le (n1 (x + -(hcs H hs).lim)) (R.ofQ (invSucc (2 * H.ω k + 1) + invSucc (2 * H.ω k + 1))))
    (hcs_zs H hs (hμ H (2 * H.ω k + 1) + k)) (CauchySeq.lim_spec (hcs H hs) (2 * H.ω k + 1) (hμ H (2 * H.ω k + 1) + k) (Nat.le_add_right _ _))
  have hU := H.hU k _ _ (hseq_win H hs (hμ H (2 * H.ω k + 1) + k)) (hlim_win H hs)
    (R.le_trans hi (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_refl' _) (Q.le_of_le_of_eqv (Q.le_refl _) (by pring)))))
  have hG := G_root H (hseq_win H hs (hμ H (2 * H.ω k + 1) + k)) (hseq H hs (hμ H (2 * H.ω k + 1) + k)).2.1
  have hE : Q.Le (invSucc (H.E (hμ H (2 * H.ω k + 1) + k))) (invSucc k) :=
    Q.invSucc_anti (Nat.le_trans (Nat.le_add_left k _) (Egrow H _))
  refine R.le_trans (norm_le_sub' (G (hseq H hs (hμ H (2 * H.ω k + 1) + k)).1) _)
    (R.le_trans (R.add_le_add (R.le_trans hG (R.ofQ_le hE)) hU) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (qn 2 * invSucc k))) fun vv => by show Q.Eqv ((invSucc k) + (invSucc k)) ((0) + (qn 2 * invSucc k)); pring


end C

end TDLean.PureReal
