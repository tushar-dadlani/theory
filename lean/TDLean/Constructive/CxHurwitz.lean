/-
  TDLean.Constructive.CxHurwitz -- **W436: an exact zero from a family of monic models (Hurwitz, constructively)**.

  `Cx.HurM G`: monic polynomials `P n` with scales `κ_n ≤ 1`, `‖G − κ_n P_n‖ ≤ e_n = 1/(E_n+1)` on a window `W`
  (`E_{n+1} ≥ 2E_n + 1`), and **`‖κ_n P_n(x)‖ ≥ 2e_n` wherever `x` is `1/(4S_n+4)` away from the at most `B`
  listed roots `Near n`** (`S_{n+1} = 2S_n + 1`).  Starting from a root `a₀` of `P 0`:
  * the box `Cx.hbox` around the current root `a_n` (scale `1/(S_n+1)`, edges away from `Near n`) has
    `‖κ_{n+1}P_{n+1} − κ_n P_n‖ + e_n/2 ≤ 2e_n ≤ ‖κ_n P_n‖` on its boundary, so by Rouché (`Cx.rouche_count_sc2`)
    `P_{n+1}` has as many roots inside as `P_n`, which has `a_n` (`Cx.ins_pos`);
  * the next root `a_{n+1}` is the first of them (**data**: `Cx.hseq`), within `(2B+3)/(S_n+1)` of `a_n`;
  * the roots form a Cauchy sequence, every box stays in `W`, and the limit `z` has **`G(z) = 0`**, since
    `‖G(a_n)‖ ≤ e_n` (**`Cx.hurwitz_zero`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHurBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The scales `S_{n+1} = 2S_n + 1`. -/
def Sc (S0 : Nat) : Nat → Nat
  | 0 => S0
  | n + 1 => 2 * Sc S0 n + 1

theorem Sc_ge (S0 : Nat) : ∀ n, n ≤ Sc S0 n
  | 0 => Nat.zero_le _
  | n + 1 => by have := Sc_ge S0 n; show n + 1 ≤ 2 * Sc S0 n + 1; omega

/-- **A family of monic models** of `G` on the window `W`. -/
structure HurM (G : Cx → Cx) where
  d : Nat → Nat
  P : Nat → List Cx
  hlen : ∀ n, (P n).length = d n + 2
  hlead : ∀ n, Eqv (pcoef (P n) (d n + 1)) (ofR (R.ofQ 1))
  κ : Nat → Q
  κpos : ∀ n, Q.Lt 0 (κ n)
  κle : ∀ n, Q.Le (κ n) 1
  E : Nat → Nat
  Edbl : ∀ n, 2 * E n + 1 ≤ E (n + 1)
  B : Nat
  Near : Nat → List Cx
  nearLen : ∀ n, (Near n).length ≤ B
  S0 : Nat
  W : Rct
  MW : Nat
  hMW : 1 ≤ MW
  wx1 : Q.Le (-(mq MW)) W.x1
  wx2 : Q.Le W.x2 (mq MW)
  wy1 : Q.Le (-(mq MW)) W.y1
  wy2 : Q.Le W.y2 (mq MW)
  ω : Nat → Nat
  hU : ∀ k x y, W.In x → W.In y → R.Le (norm (x + -y)) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (G x + -G y)) (R.ofQ (invSucc k))
  hmod : ∀ n x, W.In x → R.Le (norm (G x + -(ofR (R.ofQ (κ n)) * peval (P n) x))) (R.ofQ (invSucc (E n)))
  hgood : ∀ n x, W.In x → (∀ a, a ∈ Near n → R.Le (R.ofQ (invSucc (4 * Sc S0 n + 3))) (norm (x + -a))) →
    R.Le (R.ofQ (mq 2 * invSucc (E n))) (norm (ofR (R.ofQ (κ n)) * peval (P n) x))

variable {G : Cx → Cx} (H : HurM G)

/-- The drift allowance `(4B+6)(1/(S₀+1) − 1/(S_n+1))`. -/
abbrev hD (n : Nat) : Q := mq (4 * H.B + 6) * (invSucc H.S0 + -invSucc (Sc H.S0 n))

/-- The start: a root `a₀` of `P 0` with `a₀ ± (4B+6)/(S₀+1)` inside `W`. -/
structure HurStart (a0 : Cx) : Prop where
  mem : a0 ∈ (pfactor (H.d 0 + 1) (H.P 0) (H.hlen 0) (H.hlead 0)).1
  x1 : R.Le (R.ofQ H.W.x1) (a0.re + -R.ofQ (mq (4 * H.B + 6) * invSucc H.S0))
  x2 : R.Le (a0.re + R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) (R.ofQ H.W.x2)
  y1 : R.Le (R.ofQ H.W.y1) (a0.im + -R.ofQ (mq (4 * H.B + 6) * invSucc H.S0))
  y2 : R.Le (a0.im + R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) (R.ofQ H.W.y2)

/-- The invariant at stage `n`: a root of `P n`, drifted at most `hD n` from `a₀`. -/
def HInv (a0 : Cx) (n : Nat) (a : Cx) : Prop :=
  a ∈ (pfactor (H.d n + 1) (H.P n) (H.hlen n) (H.hlead n)).1 ∧
  R.Le (R.abs (a.re + -a0.re)) (R.ofQ (hD H n)) ∧ R.Le (R.abs (a.im + -a0.im)) (R.ofQ (hD H n))

/-- The box at stage `n` around `a`. -/
abbrev hb (n : Nat) (a : Cx) : Rct := hbox H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a

theorem lo_absR {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le (y + -R.ofQ c) x :=
  R.le_trans (R.add_le_add (R.le_refl y) (R.neg_le_neg (R.le_trans (R.neg_le_abs _) h)))
    (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0)
      fun v => by qring))

theorem hi_absR {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le x (y + R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring)) (R.add_le_add (R.le_refl y) (R.le_trans (R.le_abs_self' _) h))

theorem qneg_nonpos {q : Q} (h : Q.Le 0 q) : Q.Le (-q) 0 := by
  unfold Q.Le at h ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  omega

/-- `hD n + (2B+3)/(S_n+1) ≤ (4B+6)/(S₀+1)`. -/
theorem hD_room (n : Nat) : Q.Le (hD H n + mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)) (mq (4 * H.B + 6) * invSucc H.S0) :=
  Q.le_of_eqv_of_le (a := mq (4 * H.B + 6) * invSucc H.S0 + -(mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (by qeq)
    (Q.le_of_le_of_eqv (qadd_l _ (qneg_nonpos (qms_nonneg _ _))) (by qeq))

theorem hb_re {a0 a : Cx} {n : Nat} (hi : HInv H a0 n a) {z : Cx} (hz : (hb H n a).In z) :
    R.Le (a0.re + -R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) z.re ∧ R.Le z.re (a0.re + R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) := by
  have hs := (hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a hz).1
  have hr := R.ofQ_le (hD_room H n)
  have hm : R.Le (R.ofQ (mq (2 * H.B + 1 + 1) * invSucc (Sc H.S0 n))) (R.ofQ (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) :=
    R.ofQ_le (qms_le (by omega))
  constructor
  · refine R.le_trans ?_ (R.le_trans (R.add_le_add (lo_absR hi.2.1) (R.le_refl _)) hs.1)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv ?_)
    exact RE.eqv [a0.re] (e1 := .add (.var 0) (.neg (.const (hD H n + mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      (e2 := .add (.add (.var 0) (.neg (.const (hD H n)))) (.neg (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      fun v => by qrc
  · refine R.le_trans hs.2 (R.le_trans (R.add_le_add (hi_absR hi.2.1) hm) ?_)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) hr)
    exact RE.eqv [a0.re] (e1 := .add (.add (.var 0) (.const (hD H n))) (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))))
      (e2 := .add (.var 0) (.const (hD H n + mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) fun v => by qrc

theorem hb_im {a0 a : Cx} {n : Nat} (hi : HInv H a0 n a) {z : Cx} (hz : (hb H n a).In z) :
    R.Le (a0.im + -R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) z.im ∧ R.Le z.im (a0.im + R.ofQ (mq (4 * H.B + 6) * invSucc H.S0)) := by
  have hs := (hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a hz).2
  have hr := R.ofQ_le (hD_room H n)
  have hm : R.Le (R.ofQ (mq (2 * H.B + 1 + 1) * invSucc (Sc H.S0 n))) (R.ofQ (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) :=
    R.ofQ_le (qms_le (by omega))
  constructor
  · refine R.le_trans ?_ (R.le_trans (R.add_le_add (lo_absR hi.2.2) (R.le_refl _)) hs.1)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv ?_)
    exact RE.eqv [a0.im] (e1 := .add (.var 0) (.neg (.const (hD H n + mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      (e2 := .add (.add (.var 0) (.neg (.const (hD H n)))) (.neg (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))))
      fun v => by qrc
  · refine R.le_trans hs.2 (R.le_trans (R.add_le_add (hi_absR hi.2.2) hm) ?_)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) hr)
    exact RE.eqv [a0.im] (e1 := .add (.add (.var 0) (.const (hD H n))) (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))))
      (e2 := .add (.var 0) (.const (hD H n + mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n)))) fun v => by qrc

/-- **Every box lies in the window.** -/
theorem hb_win {a0 a : Cx} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) {z : Cx} (hz : (hb H n a).In z) :
    H.W.In z :=
  ⟨⟨R.le_trans hs.x1 (hb_re H hi hz).1, R.le_trans (hb_re H hi hz).2 hs.x2⟩,
   ⟨R.le_trans hs.y1 (hb_im H hi hz).1, R.le_trans (hb_im H hi hz).2 hs.y2⟩⟩

theorem qabs_le_of {q : Q} {M : Nat} (h1 : Q.Le (-(mq M)) q) (h2 : Q.Le q (mq M)) : Q.Le (Q.abs q) (mq M) := by
  unfold Q.Le Q.abs at *; simp only [neg_num, neg_den, mq, ofInt] at *
  have e : -(M : Int) * (q.den : Int) = -((M : Int) * q.den) := by iring
  rcases Int.natAbs_eq q.num with h | h <;> omega

theorem win_q {a b : Q} {x : R} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) : Q.Le a b :=
  R.ofQ_le_reflect (R.le_trans h1 h2)

/-- **The boxes have bounded corners.** -/
theorem hb_bd {a0 a : Cx} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) : (hb H n a).Bd H.MW := by
  have lx := Q.le_of_lt (hb H n a).hx
  have ly := Q.le_of_lt (hb H n a).hy
  have c11 := hb_win H hs hi (z := ⟨R.ofQ (hb H n a).x1, R.ofQ (hb H n a).y1⟩)
    ⟨⟨R.le_refl _, R.ofQ_le lx⟩, ⟨R.le_refl _, R.ofQ_le ly⟩⟩
  have c22 := hb_win H hs hi (z := ⟨R.ofQ (hb H n a).x2, R.ofQ (hb H n a).y2⟩)
    ⟨⟨R.ofQ_le lx, R.le_refl _⟩, ⟨R.ofQ_le ly, R.le_refl _⟩⟩
  exact ⟨qabs_le_of (Q.le_trans H.wx1 (R.ofQ_le_reflect c11.1.1)) (Q.le_trans (R.ofQ_le_reflect (R.le_trans (R.ofQ_le lx) c22.1.2)) H.wx2),
    qabs_le_of (Q.le_trans H.wx1 (R.ofQ_le_reflect (R.le_trans c11.1.1 (R.ofQ_le lx)))) (Q.le_trans (R.ofQ_le_reflect c22.1.2) H.wx2),
    qabs_le_of (Q.le_trans H.wy1 (R.ofQ_le_reflect c11.2.1)) (Q.le_trans (R.ofQ_le_reflect (R.le_trans (R.ofQ_le ly) c22.2.2)) H.wy2),
    qabs_le_of (Q.le_trans H.wy1 (R.ofQ_le_reflect (R.le_trans c11.2.1 (R.ofQ_le ly)))) (Q.le_trans (R.ofQ_le_reflect c22.2.2) H.wy2)⟩

theorem κnorm (n : Nat) : R.Le (norm (ofR (R.ofQ (H.κ n)))) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (Q.le_of_lt (H.κpos n))))))
    (R.ofQ_le (H.κle n))

theorem κ_low (n : Nat) : Q.Le (invSucc (H.κ n).den) (H.κ n) := by
  have h := H.κpos n
  unfold Q.Lt at h; unfold Q.Le invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  push_cast
  have h1 : (1 : Int) * ((H.κ n).den + 1) ≤ (H.κ n).num * ((H.κ n).den + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

def κapart (n : Nat) : Apart0 (ofR (R.ofQ (H.κ n))) :=
  ⟨(H.κ n).den, R.le_trans (R.ofQ_le (κ_low H n)) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (Q.le_of_lt (H.κpos n)))))))⟩

theorem e2' (E : Nat) : Q.Eqv (mq 2 * invSucc E) (invSucc E + invSucc E) := by qeq

theorem Egrow : ∀ n, n ≤ H.E n
  | 0 => Nat.zero_le _
  | n + 1 => by have := Egrow n; have := H.Edbl n; omega

theorem tri2 (A B G : Cx) : R.Le (norm (A + -B)) (norm (G + -A) + norm (G + -B)) :=
  R.le_trans (R.le_of_eqv (norm_respects (sub_split_eqv A G B))) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects
      ⟨RE.eqv [A.re, G.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring,
       RE.eqv [A.im, G.im] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring⟩)))
      (R.le_refl _)))

/-- At a good point: `‖κ_n P_n‖ ≥ e_n`. -/
theorem good_low {n : Nat} {x : Cx} (hW : H.W.In x)
    (hf : ∀ a, a ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (x + -a))) :
    R.Le (R.ofQ (invSucc (H.E n))) (norm (peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x)) :=
  R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (a := invSucc (H.E n))
      (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.eqv_symm (e2' _))))
    (R.le_trans (H.hgood n x hW hf) (R.le_of_eqv (norm_respects (eqv_symm (peval_pscale _ _ x)))))

/-- At a good point: `‖κ_{n+1}P_{n+1} − κ_n P_n‖ + e_n/2 ≤ ‖κ_n P_n‖`. -/
theorem good_rou {n : Nat} {x : Cx} (hW : H.W.In x)
    (hf : ∀ a, a ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (x + -a))) :
    R.Le (norm (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))) x + -peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x) +
      R.ofQ (invSucc (2 * H.E n + 1))) (norm (peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x)) := by
  have h1 := H.hmod (n + 1) x hW
  have h0 := H.hmod n x hW
  have hmono : R.Le (R.ofQ (invSucc (H.E (n + 1)))) (R.ofQ (invSucc (2 * H.E n + 1))) := R.ofQ_le (invSucc_anti (H.Edbl n))
  have hd : R.Le (norm (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))) x + -peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n)) x))
      (R.ofQ (invSucc (2 * H.E n + 1)) + R.ofQ (invSucc (H.E n))) :=
    R.le_trans (R.le_of_eqv (norm_respects (add_respects (peval_pscale _ _ x) (neg_respects (peval_pscale _ _ x)))))
      (R.le_trans (tri2 _ _ (G x)) (R.add_le_add (R.le_trans h1 hmono) h0))
  refine R.le_trans (R.add_le_add hd (R.le_refl _)) (R.le_trans ?_ (R.le_trans (H.hgood n x hW hf)
    (R.le_of_eqv (norm_respects (eqv_symm (peval_pscale _ _ x))))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc (2 * H.E n + 1))) (.const (invSucc (H.E n))))
    (.const (invSucc (2 * H.E n + 1)))) (e2 := .const (mq 2 * invSucc (H.E n))) fun _ => by simp only [RE.ev]; qeq)

/-- The boundary of the box is good. -/
theorem hb_edges {a0 a : Cx} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) (t : R) :
    (H.W.In (hp (hb H n a).y1 (hb H n a).x1 (hb H n a).x2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (hp (hb H n a).y1 (hb H n a).x1 (hb H n a).x2 t + -w))) ∧
    (H.W.In (hp (hb H n a).y2 (hb H n a).x1 (hb H n a).x2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (hp (hb H n a).y2 (hb H n a).x1 (hb H n a).x2 t + -w))) ∧
    (H.W.In (vp (hb H n a).x1 (hb H n a).y1 (hb H n a).y2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (vp (hb H n a).x1 (hb H n a).y1 (hb H n a).y2 t + -w))) ∧
    (H.W.In (vp (hb H n a).x2 (hb H n a).y1 (hb H n a).y2 t) ∧
      ∀ w, w ∈ H.Near n → R.Le (R.ofQ (invSucc (4 * Sc H.S0 n + 3))) (norm (vp (hb H n a).x2 (hb H n a).y1 (hb H n a).y2 t + -w))) := by
  have lx := Q.le_of_lt (hb H n a).hx
  have ly := Q.le_of_lt (hb H n a).hy
  exact ⟨⟨hb_win H hs hi (hp_in _ (Q.le_refl _) ly t), fun w hw => (hbox_edge _ _ _ _ a w hw t).1⟩,
    ⟨hb_win H hs hi (hp_in _ ly (Q.le_refl _) t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.1⟩,
    ⟨hb_win H hs hi (vp_in _ (Q.le_refl _) lx t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.2.1⟩,
    ⟨hb_win H hs hi (vp_in _ lx (Q.le_refl _) t), fun w hw => (hbox_edge _ _ _ _ a w hw t).2.2.2⟩⟩

theorem hb_rou {a0 a : Cx} {n : Nat} (hs : HurStart H a0) (hi : HInv H a0 n a) :
    BdRou (hb H n a) (peval (pscale (ofR (R.ofQ (H.κ (n + 1)))) (H.P (n + 1))))
      (peval (pscale (ofR (R.ofQ (H.κ n))) (H.P n))) (2 * H.E n + 1) := fun t =>
  have e := hb_edges H hs hi t
  ⟨good_rou H e.1.1 e.1.2, good_rou H e.2.1.1 e.2.1.2, good_rou H e.2.2.1.1 e.2.2.1.2, good_rou H e.2.2.2.1 e.2.2.2.2⟩

/-! ## The recursion -/

/-- **The next root** (data): the first root of `P_{n+1}` inside the box around `a`. -/
def hstep {a0 : Cx} (hs : HurStart H a0) (n : Nat) (a : Cx) (hi : HInv H a0 n a) : Cx :=
  insHead (poly_wind_lb (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1))
    (lowf_sc (κnorm H (n + 1)) (rou_lowF (hb_rou H hs hi)))).1.1

theorem hstep_len {a0 : Cx} (hs : HurStart H a0) (n : Nat) (a : Cx) (hi : HInv H a0 n a) :
    1 ≤ (poly_wind_lb (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1))
      (lowf_sc (κnorm H (n + 1)) (rou_lowF (hb_rou H hs hi)))).1.1.length := by
  rw [rouche_count_sc2 (hb_bd H hs hi) H.hMW (H.hlen (n + 1)) (H.hlead (n + 1)) (H.hlen n) (H.hlead n)
    (κapart H (n + 1)) (κnorm H (n + 1)) (κapart H n) (κnorm H n) (hb_rou H hs hi)]
  exact ins_pos (hb_bd H hs hi) H.hMW (H.hlen n) (H.hlead n) _ hi.1 (hbox_in _ _ _ _ a)

theorem hstep_mem {a0 : Cx} (hs : HurStart H a0) (n : Nat) (a : Cx) (hi : HInv H a0 n a) :
    hstep H hs n a hi ∈ (pfactor (H.d (n + 1) + 1) (H.P (n + 1)) (H.hlen (n + 1)) (H.hlead (n + 1))).1 ∧
      (hb H n a).In (hstep H hs n a hi) :=
  ins_mem _ _ _ _ _ (insHead_mem (hstep_len H hs n a hi))

theorem abs_win {x y : R} {c c' : Q} (h1 : R.Le (y + -R.ofQ c) x) (h2 : R.Le x (y + R.ofQ c')) (hc : Q.Le c' c) :
    R.Le (R.abs (x + -y)) (R.ofQ c) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_trans h2 (R.add_le_add (R.le_refl _) (R.ofQ_le hc))) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [y] (e1 := .add (.add (.var 0) (.const c)) (.neg (.var 0))) (e2 := .const c) fun v => by qrc)))
    (R.le_trans (R.neg_le_neg (R.add_le_add h1 (R.le_refl _))) (R.le_of_eqv (RE.eqv [y]
      (e1 := .neg (.add (.add (.var 0) (.neg (.const c))) (.neg (.var 0)))) (e2 := .const c) fun v => by qrc)))

theorem hstep_near {a0 : Cx} (hs : HurStart H a0) (n : Nat) (a : Cx) (hi : HInv H a0 n a) :
    R.Le (R.abs ((hstep H hs n a hi).re + -a.re)) (R.ofQ (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) ∧
    R.Le (R.abs ((hstep H hs n a hi).im + -a.im)) (R.ofQ (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) := by
  have hb := hbox_sub H.B (Sc H.S0 n) (H.Near n) (H.nearLen n) a (hstep_mem H hs n a hi).2
  exact ⟨abs_win hb.1.1 hb.1.2 (qms_le (by omega)), abs_win hb.2.1 hb.2.2 (qms_le (by omega))⟩

theorem hD_succ (n : Nat) : Q.Eqv (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n) (hD H (n + 1)) := by
  show Q.Eqv _ (mq (4 * H.B + 6) * (invSucc H.S0 + -invSucc (2 * Sc H.S0 n + 1)))
  qeq

theorem abs_tri3 (x y z : R) : R.Le (R.abs (x + -z)) (R.abs (x + -y) + R.abs (y + -z)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, y, z] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qring))) (R.abs_add_le _ _)

theorem hstep_inv {a0 : Cx} (hs : HurStart H a0) (n : Nat) (a : Cx) (hi : HInv H a0 n a) :
    HInv H a0 (n + 1) (hstep H hs n a hi) := by
  have hn := hstep_near H hs n a hi
  have e := R.ofQ_eqv (hD_succ H n)
  exact ⟨(hstep_mem H hs n a hi).1,
    R.le_trans (abs_tri3 _ a.re _) (R.le_trans (R.add_le_add hn.1 hi.2.1) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .add (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (.const (hD H n)))
      (e2 := .const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n)) fun _ => Q.eqv_refl _) e))),
    R.le_trans (abs_tri3 _ a.im _) (R.le_trans (R.add_le_add hn.2 hi.2.2) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .add (.const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))) (.const (hD H n)))
      (e2 := .const (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n) + hD H n)) fun _ => Q.eqv_refl _) e)))⟩

theorem abs_self0 (x : R) {c : Q} (hc : Q.Le 0 c) : R.Le (R.abs (x + -x)) (R.ofQ c) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le hc)

theorem hD0_nonneg : Q.Le 0 (hD H 0) := Q.le_of_le_of_eqv (Q.le_refl 0) (by show Q.Eqv 0 (mq (4 * H.B + 6) * (invSucc H.S0 + -invSucc H.S0)); qeq)

theorem hinv0 {a0 : Cx} (hs : HurStart H a0) : HInv H a0 0 a0 :=
  ⟨hs.mem, abs_self0 _ (hD0_nonneg H), abs_self0 _ (hD0_nonneg H)⟩

/-- **The roots `a_n`**, with their invariants (data). -/
def hseq {a0 : Cx} (hs : HurStart H a0) : (n : Nat) → {a : Cx // HInv H a0 n a}
  | 0 => ⟨a0, hinv0 H hs⟩
  | n + 1 => ⟨hstep H hs n (hseq hs n).1 (hseq hs n).2, hstep_inv H hs n (hseq hs n).1 (hseq hs n).2⟩

/-! ## The limit -/

theorem step_eqv (n : Nat) : Q.Eqv (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 n))
    (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + 1)))) := by
  show Q.Eqv _ (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (2 * Sc H.S0 n + 1)))
  qeq

/-- **Telescoping**: `|Re a_{n+j} − Re a_n| ≤ (4B+6)(s_n − s_{n+j})`, likewise `Im`. -/
theorem tele {a0 : Cx} (hs : HurStart H a0) (n : Nat) : ∀ j,
    R.Le (R.abs ((hseq H hs (n + j)).1.re + -(hseq H hs n).1.re))
      (R.ofQ (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))) ∧
    R.Le (R.abs ((hseq H hs (n + j)).1.im + -(hseq H hs n).1.im))
      (R.ofQ (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j)))))
  | 0 => by
    simp only [Nat.add_zero]
    exact ⟨abs_self0 _ (Q.le_of_le_of_eqv (Q.le_refl 0) (by qeq)), abs_self0 _ (Q.le_of_le_of_eqv (Q.le_refl 0) (by qeq))⟩
  | j + 1 => by
    have ih := tele hs n j
    have hn := hstep_near H hs (n + j) (hseq H hs (n + j)).1 (hseq H hs (n + j)).2
    have e : Q.Eqv (mq (2 * H.B + 2 + 1) * invSucc (Sc H.S0 (n + j)) +
        mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))
        (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + (j + 1))))) := by
      show Q.Eqv _ (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (2 * Sc H.S0 (n + j) + 1)))
      qeq
    exact ⟨R.le_trans (abs_tri3 _ (hseq H hs (n + j)).1.re _) (R.le_trans (R.add_le_add hn.1 ih.1)
        (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _)
          (R.ofQ_eqv e)))),
      R.le_trans (abs_tri3 _ (hseq H hs (n + j)).1.im _) (R.le_trans (R.add_le_add hn.2 ih.2)
        (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _)
          (R.ofQ_eqv e))))⟩

theorem tele_le (n j : Nat) : Q.Le (mq (4 * H.B + 6) * (invSucc (Sc H.S0 n) + -invSucc (Sc H.S0 (n + j))))
    (mq (4 * H.B + 6) * invSucc (Sc H.S0 n)) :=
  Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (a := mq (4 * H.B + 6) * invSucc (Sc H.S0 n) + -(mq (4 * H.B + 6) * invSucc (Sc H.S0 (n + j))))
    (by qeq) (qadd_l _ (qneg_nonpos (qms_nonneg _ _)))) (by qeq)

/-- The modulus `μ k = 4(4B+6)(k+1)`. -/
abbrev hμ (k : Nat) : Nat := 4 * (4 * H.B + 6) * (k + 1)

theorem hμ_q (k : Nat) : Q.Le (mq (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) + mq (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) +
    (mq (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)) + mq (4 * H.B + 6) * invSucc (Sc H.S0 (hμ H k)))) (invSucc k) := by
  have h1 := Sc_ge H.S0 (hμ H k)
  generalize Sc H.S0 (hμ H k) = N at h1
  refine Q.le_of_eqv_of_le (a := mq (4 * (4 * H.B + 6)) * invSucc N) (by qeq) ?_
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have h3 : ((4 * (4 * H.B + 6) * (k + 1) : Nat) : Int) ≤ (N : Int) := Int.ofNat_le.mpr h1
  have h2 : ((4 * (4 * H.B + 6) * (k + 1) : Nat) : Int) = 4 * (4 * (H.B : Int) + 6) * ((k : Int) + 1) := by push_cast; iring
  have e1 : (4 * (4 * (H.B : Int) + 1 + 1 + 1 + 1 + 1 + 1) * 1 * ((k : Int) + 1)) = 4 * (4 * (H.B : Int) + 6) * ((k : Int) + 1) := by iring
  have e2 : (1 : Int) * (1 * ((N : Int) + 1)) = (N : Int) + 1 := by iring
  rw [e1, e2]; omega

theorem hseq_close {a0 : Cx} (hs : HurStart H a0) (k i j : Nat) (hi : hμ H k ≤ i) (hj : hμ H k ≤ j) :
    R.Le (norm ((hseq H hs i).1 + -(hseq H hs j).1)) (R.ofQ (invSucc k)) := by
  obtain ⟨di, rfl⟩ : ∃ di, i = hμ H k + di := ⟨i - hμ H k, by omega⟩
  obtain ⟨dj, rfl⟩ : ∃ dj, j = hμ H k + dj := ⟨j - hμ H k, by omega⟩
  have ti := tele H hs (hμ H k) di
  have tj := tele H hs (hμ H k) dj
  have bi := R.ofQ_le (tele_le H (hμ H k) di)
  have bj := R.ofQ_le (tele_le H (hμ H k) dj)
  have hre := R.le_trans (abs_tri3 _ (hseq H hs (hμ H k)).1.re _) (R.add_le_add (R.le_trans ti.1 bi)
    (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (R.le_trans tj.1 bj)))
  have him := R.le_trans (abs_tri3 _ (hseq H hs (hμ H k)).1.im _) (R.add_le_add (R.le_trans ti.2 bi)
    (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (R.le_trans tj.2 bj)))
  refine R.le_trans (R.add_le_add hre him) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (hμ_q H k)))
  exact RE.eqv [] (e1 := .add (.add (.const _) (.const _)) (.add (.const _) (.const _))) (e2 := .const _) fun _ => Q.eqv_refl _

/-- **The roots form a Cauchy sequence.** -/
def hcs {a0 : Cx} (hs : HurStart H a0) : CauchySeq := ⟨fun n => (hseq H hs n).1, hμ H, hseq_close H hs⟩

theorem re_le_lim (a z : Cx) : R.Le a.re (z.re + norm (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a.re, z.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (abs_re_le (a + -z))))

theorem lim_le_re (a z : Cx) : R.Le z.re (a.re + norm (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a.re, z.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_abs _) (abs_re_le (a + -z))))

theorem im_le_lim (a z : Cx) : R.Le a.im (z.im + norm (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a.im, z.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (abs_im_le (a + -z))))

theorem lim_le_im (a z : Cx) : R.Le z.im (a.im + norm (a + -z)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a.im, z.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_abs _) (abs_im_le (a + -z))))

theorem two_k (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k)) (R.ofQ (ofInt ((2 : Nat) : Int) * invSucc k)) :=
  R.ofQ_eqv (by qeq)

theorem hseq_win {a0 : Cx} (hs : HurStart H a0) (n : Nat) : H.W.In (hseq H hs n).1 :=
  hb_win H hs (hseq H hs n).2 (hbox_in _ _ _ _ _)

/-- **The limit lies in the window.** -/
theorem hlim_win {a0 : Cx} (hs : HurStart H a0) : H.W.In (hcs H hs).lim := by
  have near : ∀ k, R.Le (norm ((hseq H hs (hμ H k)).1 + -(hcs H hs).lim)) (R.ofQ (ofInt ((2 : Nat) : Int) * invSucc k)) :=
    fun k => R.le_trans (CauchySeq.lim_spec (hcs H hs) k (hμ H k) (Nat.le_refl _)) (R.le_of_eqv (two_k k))
  refine ⟨⟨R.le_of_le_add_small (c := 2) fun k => ?_, R.le_of_le_add_small (c := 2) fun k => ?_⟩,
    ⟨R.le_of_le_add_small (c := 2) fun k => ?_, R.le_of_le_add_small (c := 2) fun k => ?_⟩⟩
  · exact R.le_trans (hseq_win H hs (hμ H k)).1.1 (R.le_trans (re_le_lim _ _) (R.add_le_add (R.le_refl _) (near k)))
  · exact R.le_trans (lim_le_re _ _) (R.add_le_add (hseq_win H hs (hμ H k)).1.2 (near k))
  · exact R.le_trans (hseq_win H hs (hμ H k)).2.1 (R.le_trans (im_le_lim _ _) (R.add_le_add (R.le_refl _) (near k)))
  · exact R.le_trans (lim_le_im _ _) (R.add_le_add (hseq_win H hs (hμ H k)).2.2 (near k))

theorem norm_le_sub' (x y : Cx) : R.Le (norm y) (norm x + norm (x + -y)) :=
  R.le_trans (R.le_of_eqv (norm_respects (show Eqv y (x + -(x + -y)) from
    ⟨RE.eqv [x.re, y.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring,
     RE.eqv [x.im, y.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring⟩)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))

/-- `‖G(a_n)‖ ≤ e_n` at a root of the model. -/
theorem G_root {n : Nat} {a : Cx} (hW : H.W.In a)
    (ha : a ∈ (pfactor (H.d n + 1) (H.P n) (H.hlen n) (H.hlead n)).1) :
    R.Le (norm (G a)) (R.ofQ (invSucc (H.E n))) := by
  have h0 := pfactor_root (H.hlen n) (H.hlead n) ha
  have e : Eqv (G a + -(ofR (R.ofQ (H.κ n)) * peval (H.P n) a)) (G a) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects (eqv_refl _) h0) (mul_zero_eqv _))))
      ⟨RE.eqv [(G a).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc,
       RE.eqv [(G a).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc⟩
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (norm_respects e))) (H.hmod n a hW)

/-- **Hurwitz, constructively: the model roots converge to an exact zero of `G` in the window.** -/
theorem hurwitz_zero {a0 : Cx} (hs : HurStart H a0) : ∃ z, H.W.In z ∧ Eqv (G z) (ofR (R.ofQ 0)) := by
  refine ⟨(hcs H hs).lim, hlim_win H hs, eqv_zero_of_norm (R.le_of_le_add_small (c := 2) fun k => ?_)⟩
  have hi := CauchySeq.lim_spec (hcs H hs) (2 * H.ω k + 1) (hμ H (2 * H.ω k + 1) + k) (Nat.le_add_right _ _)
  have hU := H.hU k _ _ (hseq_win H hs (hμ H (2 * H.ω k + 1) + k)) (hlim_win H hs)
    (R.le_trans hi (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_refl _) (Q.le_of_le_of_eqv (Q.le_refl _) (by qeq)))))
  have hG := G_root H (hseq_win H hs (hμ H (2 * H.ω k + 1) + k)) (hseq H hs (hμ H (2 * H.ω k + 1) + k)).2.1
  have hE : Q.Le (invSucc (H.E (hμ H (2 * H.ω k + 1) + k))) (invSucc k) :=
    invSucc_anti (Nat.le_trans (by omega) (Egrow H _))
  refine R.le_trans (norm_le_sub' (G (hseq H hs (hμ H (2 * H.ω k + 1) + k)).1) _)
    (R.le_trans (R.add_le_add (R.le_trans hG (R.ofQ_le hE)) hU) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun _ => by simp only [RE.ev]; qeq

end Cx

end TDLean.Constructive
