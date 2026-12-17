/-
  TDLean.Constructive.DerivRules -- sum, product and chain rules for `R.HasDerivOnR`.

  Each rule is an algebraic identity of remainders, done by reflection (`RE.eqv`), followed by
  inequalities: the triangle inequality (`RE.le`), and a few order facts proved directly because
  they depend on hypotheses (`R.add_le_add`, a bounded factor `R.abs_mul_le_of`, a nonnegative
  rational factor `R.mul_le_mul_ofQ`). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.RAlg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Order facts for the reals -/

theorem R.le_of_le_of_eqv {a b c : R} (h : R.Le a b) (e : R.Eqv b c) : R.Le a c :=
  R.le_trans h (R.le_of_eqv e)

theorem R.le_of_eqv_of_le {a b c : R} (e : R.Eqv a b) (h : R.Le b c) : R.Le a c :=
  R.le_trans (R.le_of_eqv e) h

theorem R.abs_respects {a b : R} (h : R.Eqv a b) : R.Eqv (R.abs a) (R.abs b) := fun n =>
  Q.le_trans (abs_abs_sub_le _ _) (h n)

theorem four_eqv (n : Nat) :
    Eqv ((invSucc (2 * n + 1) + invSucc (2 * n + 1)) + (invSucc (2 * n + 1) + invSucc (2 * n + 1)))
      (invSucc n + invSucc n) :=
  Q.add_respects (invSucc_double n) (invSucc_double n)

/-- `a ≤ b`, `c ≤ d` give `a + c ≤ b + d`. -/
theorem R.add_le_add {a b c d : R} (h1 : R.Le a b) (h2 : R.Le c d) : R.Le (a + c) (b + d) :=
  fun n => by
    change Q.Le (a.seq (2 * n + 1) + c.seq (2 * n + 1))
      ((b.seq (2 * n + 1) + d.seq (2 * n + 1)) + (invSucc n + invSucc n))
    refine Q.le_trans (Q.add_le_add (h1 _) (h2 _)) (Q.le_of_le_of_eqv (Q.le_refl _) ?_)
    refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl _) (four_eqv n))
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- The index at which a product reads its factors. -/
def pidx (a b : R) (m : Nat) : Nat :=
  2 * (R.bound a + R.bound b) * m + 2 * (R.bound a + R.bound b) - 1

theorem le_pidx (a b : R) (m : Nat) : m ≤ pidx a b m := by
  have : 2 ≤ R.bound a := Nat.le_add_left 2 _
  exact R.le_mul_idx m (by omega)

theorem R.mul_seq (a b : R) (m : Nat) : (a * b).seq m = a.seq (pidx a b m) * b.seq (pidx a b m) :=
  rfl

/-- Multiplying by a nonnegative rational, for any sign of the other factors. -/
theorem Q.mul_le_mul_left' {q a b : Q} (hq : Le 0 q) (h : Le a b) : Le (q * a) (q * b) := by
  have hn := num_nonneg_of_le hq
  unfold Le at h ⊢
  simp only [mul_num, mul_den, Int.natCast_mul]
  have hd : (0 : Int) ≤ q.num * q.den := Int.mul_nonneg hn (Int.natCast_nonneg _)
  have := Int.mul_le_mul_of_nonneg_left h hd
  calc q.num * a.num * ((q.den : Int) * b.den) = q.num * q.den * (a.num * b.den) := by iring
    _ ≤ q.num * q.den * (b.num * a.den) := this
    _ = q.num * b.num * ((q.den : Int) * a.den) := by iring

theorem err4_le (c : Nat) {p p' m : Nat} (hp : m ≤ p) (hp' : m ≤ p') :
    Le (ofInt (c : Int) * ((invSucc p + invSucc p') + (invSucc p + invSucc p)))
      (ofInt ((4 * c : Nat) : Int) * invSucc m) := by
  refine Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (add_nonneg (add_nonneg
    (invSucc_nonneg _) (invSucc_nonneg _)) (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
    (Q.add_le_add (Q.add_le_add (invSucc_anti hp) (invSucc_anti hp'))
      (Q.add_le_add (invSucc_anti hp) (invSucc_anti hp)))) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **A nonnegative rational factor preserves `≤`.** -/
theorem R.mul_le_mul_ofQ {q : Q} (hq : Q.Le 0 q) {X Y : R} (h : R.Le X Y) :
    R.Le (R.ofQ q * X) (R.ofQ q * Y) :=
  R.le_of_eventually _ _ (fun j => 4 * ceilQ q * (j + 1)) fun j m hm => by
    dsimp only at hm
    rw [R.mul_seq, R.mul_seq]
    change Q.Le (q * X.seq (pidx (R.ofQ q) X m)) (q * Y.seq (pidx (R.ofQ q) Y m) + invSucc j)
    have hr := le_pidx (R.ofQ q) X m
    have hr' := le_pidx (R.ofQ q) Y m
    generalize pidx (R.ofQ q) X m = r at hr ⊢
    generalize pidx (R.ofQ q) Y m = r' at hr' ⊢
    have s1 := Q.mul_le_mul_left' hq (h r)
    -- `|q (Y_r + 2/(r+1)) − q Y_{r'}| ≤ ⌈q⌉ (1/(r+1) + 1/(r'+1) + 2/(r+1))`
    have e : Q.Eqv (q * (Y.seq r + (invSucc r + invSucc r)) - q * Y.seq r')
        (q * ((Y.seq r - Y.seq r') + (invSucc r + invSucc r))) := by
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
    have s2 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (Q.abs_respects e) (abs_mul _ _)))
      (Q.mul_le_mul (abs_nonneg _) (abs_le_floor_succ q) (abs_nonneg _)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Y.reg r r')
          (Q.le_of_eqv (Q.eqv_refl _)))))
    have s3 := Q.le_trans s2 (err4_le (ceilQ q) hr hr')
    exact Q.le_trans s1 (Q.le_trans (Q.le_add_of_abs_sub_le s3) (Q.add_le_add (Q.le_refl _)
      (ofInt_mul_invSucc_le (by omega))))

theorem Q.abs_of_nonneg {c : Q} (hc : Le 0 c) : Eqv (Q.abs c) c := by
  have := num_nonneg_of_le hc
  unfold Eqv; change ((c.num.natAbs : Nat) : Int) * c.den = c.num * c.den
  rw [Int.natAbs_of_nonneg this]

/-- **A bounded factor**: `|u| ≤ c` (a nonnegative rational) gives `|u v| ≤ c |v|`. -/
theorem R.abs_mul_le_of {u v : R} {c : Q} (hc : Q.Le 0 c) (hu : R.Le (R.abs u) (R.ofQ c)) :
    R.Le (R.abs (u * v)) (R.ofQ c * R.abs v) :=
  R.le_of_eventually _ _ (fun j => 4 * (R.bound v + ceilQ c) * (j + 1)) fun j m hm => by
    dsimp only at hm
    change Q.Le (Q.abs ((u * v).seq m)) ((R.ofQ c * R.abs v).seq m + invSucc j)
    rw [R.mul_seq, R.mul_seq]
    change Q.Le (Q.abs (u.seq (pidx u v m) * v.seq (pidx u v m)))
      (c * Q.abs (v.seq (pidx (R.ofQ c) (R.abs v) m)) + invSucc j)
    have hr := le_pidx u v m
    have hr' := le_pidx (R.ofQ c) (R.abs v) m
    generalize pidx u v m = r at hr ⊢
    generalize pidx (R.ofQ c) (R.abs v) m = r' at hr' ⊢
    have hur : Q.Le (Q.abs (u.seq r)) (c + (invSucc r + invSucc r)) := hu r
    -- `|u_r v_r| ≤ (c + 2/(r+1)) |v_r| ≤ c |v_r| + 2/(r+1) · bound v`
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) hur (abs_nonneg _) (Q.le_refl (Q.abs (v.seq r))))
    have s2 := Q.le_of_le_of_eqv s1 (Q.eqv_trans (Q.mul_comm _ _) (Q.mul_add _ _ _))
    have s3 := Q.le_trans s2 (Q.add_le_add (Q.le_of_eqv (Q.mul_comm _ _))
      (Q.mul_le_mul (abs_nonneg _) (R.bound_spec v r) (add_nonneg (invSucc_nonneg _)
        (invSucc_nonneg _)) (Q.le_refl _)))
    -- `c |v_r| ≤ c |v_{r'}| + c (1/(r+1) + 1/(r'+1))`
    have s4 : Q.Le (c * Q.abs (v.seq r)) (c * Q.abs (v.seq r') + c * (invSucc r + invSucc r')) :=
      Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans
        (Q.abs_respects (mul_sub' c _ _)) (abs_mul _ _)))
        (Q.mul_le_mul (abs_nonneg _) (Q.le_of_eqv (Q.abs_of_nonneg hc)) (abs_nonneg _)
          (Q.le_trans (abs_abs_sub_le _ _) (v.reg r r'))))
    have tot := Q.le_trans s3 (Q.add_le_add s4 (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv tot (Q.add_assoc _ _ _)) (Q.add_le_add (Q.le_refl _) ?_)
    refine Q.le_trans (Q.add_le_add (Q.mul_le_mul hc (Q.le_ceil c)
      (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (Q.add_le_add (invSucc_anti hr) (invSucc_anti hr')))
      (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (add_nonneg (invSucc_nonneg _)
        (invSucc_nonneg _)) (Q.add_le_add (invSucc_anti hr) (invSucc_anti hr)))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (p := m) (m := j)
      (S := 2 * (R.bound v + ceilQ c)) (by
        have : 2 * (R.bound v + ceilQ c) * (j + 1) ≤ 4 * (R.bound v + ceilQ c) * (j + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega))
    change Q.Eqv (ofInt ((ceilQ c : Nat) : Int) * (invSucc m + invSucc m) +
      ofInt ((R.bound v : Nat) : Int) * (invSucc m + invSucc m)) _
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      Int.natCast_mul]
    first | iring | (push_cast; iring)

/-! ## The sum rule -/

theorem R.small_mono {h : R} {w w' : Nat} (hs : R.Le (R.abs h) (R.ofQ (invSucc w))) (hw : w' ≤ w) :
    R.Le (R.abs h) (R.ofQ (invSucc w')) :=
  R.le_trans hs (R.ofQ_le (invSucc_anti hw))

/-- `c|h| + c|h| = 2c |h|`, with `c = 1/(2k+2)`. -/
theorem R.half_add (h : R) (k : Nat) :
    R.Eqv (R.ofQ (invSucc (2 * k + 1)) * R.abs h + R.ofQ (invSucc (2 * k + 1)) * R.abs h)
      (R.ofQ (invSucc k) * R.abs h) :=
  RE.eqv [h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0)))
      (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0))))
    (e2 := .mul (.const (invSucc k)) (.abs (.var 0))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-- **The sum rule**: `(F₁ + F₂)' = G₁ + G₂`, with the modulus `ω₁(2k+1) + ω₂(2k+1)`. -/
theorem R.HasDerivOnR.add {F1 G1 F2 G2 : R → R} {M : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : R.HasDerivOnR F1 G1 M ω1) (h2 : R.HasDerivOnR F2 G2 M ω2) :
    R.HasDerivOnR (fun x => F1 x + F2 x) (fun x => G1 x + G2 x) M
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hsm
  have D1 := h1 (2 * k + 1) x h hx hh (R.small_mono hsm (Nat.le_add_right _ _))
  have D2 := h2 (2 * k + 1) x h hx hh (R.small_mono hsm (Nat.le_add_left _ _))
  -- the remainder of the sum is the sum of the remainders
  have e : R.Eqv (F1 (x + h) + F2 (x + h) + -(F1 x + F2 x) + -((G1 x + G2 x) * h))
      ((F1 (x + h) + -F1 x + -(G1 x * h)) + (F2 (x + h) + -F2 x + -(G2 x * h))) :=
    RE.eqv [F1 (x + h), F1 x, G1 x, F2 (x + h), F2 x, G2 x, h]
      (e1 := .add (.add (.add (.var 0) (.var 3)) (.neg (.add (.var 1) (.var 4))))
        (.neg (.mul (.add (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 6))))
        (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6))))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_of_le_of_eqv (R.add_le_add D1 D2) (R.half_add h k)))

/-! ## The product rule -/

theorem R.mul_comm (a b : R) : R.Eqv (a * b) (b * a) :=
  RE.eqv [a, b] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by
    simp only [RE.ev]; exact Q.mul_comm _ _

/-- `K·|h| ≤ (1/(k+1))·|h|` from the rational `K ≤ 1/(k+1)`. -/
theorem R.const_abs_le (h : R) {K L : Q} (hKL : Q.Le K L) :
    R.Le (R.ofQ K * R.abs h) (R.ofQ L * R.abs h) :=
  RE.le [h] (e1 := .mul (.const K) (.abs (.var 0))) (e2 := .mul (.const L) (.abs (.var 0)))
    fun v => by
    simp only [RE.ev]
    exact Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (abs_nonneg _) hKL) (Q.mul_comm _ _))

/-- The product rule's error constant: `2B/(k'+1) + B/(w+1)(1/(k'+1) + B) ≤ 1/(k+1)`. -/
theorem prod_K_le (B k : Nat) :
    Q.Le ((mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) +
        mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      mq B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
        (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + mq B))) (invSucc k) := by
  have a1 : Q.Le (mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) (invSucc (2 * (2 * k + 1) + 1)) :=
    ofInt_mul_invSucc_le (Nat.le_succ _)
  have a2 : Q.Le (mq B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
      (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + mq B))) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (Q.mul_nonneg (invSucc_nonneg _) (add_nonneg (invSucc_nonneg _) (ofInt_nonneg _)))
      (Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (add_nonneg (invSucc_nonneg _)
        (ofInt_nonneg _)) (Q.add_le_add (invSucc_le_one _) (Q.le_refl _)))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B * (B + 1))
      (p := B * (B + 1) * (2 * k + 1 + 1)) (m := 2 * k + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  exact Q.le_trans (Q.add_le_add (Q.add_le_add a1 a1) a2) (Q.le_of_eqv (Q.eqv_trans
    (Q.add_respects (invSucc_double _) (Q.eqv_refl _)) (invSucc_double k)))

/-- **The product rule**: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`, for `F₁` (on `x + h`), `F₂`, `G₁`, `G₂`
  bounded by `B`. Modulus `ω₁ k' + ω₂ k' + B(B+1)(2k+2)` with `k' = B(4k+4)`: the remainder is
  `F₁(x+h) D₂ + F₂(x) D₁ + G₂(x) (F₁(x+h) − F₁(x)) h`. -/
theorem R.HasDerivOnR.mul {F1 G1 F2 G2 : R → R} {M B : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : R.HasDerivOnR F1 G1 M ω1) (h2 : R.HasDerivOnR F2 G2 M ω2)
    (hF1 : ∀ x h, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
      R.Le (R.abs (F1 (x + h))) (R.ofQ (mq B)))
    (hF2 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (F2 x)) (R.ofQ (mq B)))
    (hG1 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (G1 x)) (R.ofQ (mq B)))
    (hG2 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (G2 x)) (R.ofQ (mq B))) :
    R.HasDerivOnR (fun x => F1 x * F2 x) (fun x => G1 x * F2 x + F1 x * G2 x) M
      (fun k => ω1 (B * (2 * (2 * k + 1) + 1 + 1)) + ω2 (B * (2 * (2 * k + 1) + 1 + 1)) +
        B * (B + 1) * (2 * k + 1 + 1)) := by
  intro k x h hx hh hsm
  have D1 := h1 _ x h hx hh (R.small_mono hsm (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)))
  have D2 := h2 _ x h hx hh (R.small_mono hsm (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_add_right _ _)))
  have hw := R.small_mono hsm (Nat.le_add_left (B * (B + 1) * (2 * k + 1 + 1)) _)
  have hB := ofInt_nonneg B
  -- the remainder identity
  have e : R.Eqv (F1 (x + h) * F2 (x + h) + -(F1 x * F2 x) + -((G1 x * F2 x + F1 x * G2 x) * h))
      ((F1 (x + h) * (F2 (x + h) + -F2 x + -(G2 x * h)) + F2 x * (F1 (x + h) + -F1 x +
        -(G1 x * h))) + G2 x * ((F1 (x + h) + -F1 x) * h)) :=
    RE.eqv [F1 (x + h), F2 (x + h), F1 x, F2 x, G1 x, G2 x, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
        (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))) (.var 6))))
      (e2 := .add (.add (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 3)))
          (.neg (.mul (.var 5) (.var 6)))))
        (.mul (.var 3) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6))))))
        (.mul (.var 5) (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  -- the three pieces
  have P1 := R.le_trans (R.abs_mul_le_of hB (hF1 x h hx hh)) (R.mul_le_mul_ofQ hB D2)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hF2 x hx)) (R.mul_le_mul_ofQ hB D1)
  have dF : R.Eqv (F1 (x + h) + -F1 x) ((F1 (x + h) + -F1 x + -(G1 x * h)) + G1 x * h) :=
    RE.eqv [F1 (x + h), F1 x, G1 x, h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))
        (.mul (.var 2) (.var 3))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have Q1 := R.le_of_eqv_of_le (R.abs_respects dF) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add D1 (R.abs_mul_le_of hB (hG1 x hx))))
  have Q2 := R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ h))
    (R.le_trans (R.abs_mul_le_of (invSucc_nonneg _) hw) (R.mul_le_mul_ofQ (invSucc_nonneg _) Q1))
  have P3 := R.le_trans (R.abs_mul_le_of hB (hG2 x hx)) (R.mul_le_mul_ofQ hB Q2)
  have tri := R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.abs_add_le _ _) (R.le_refl _)))
  refine R.le_trans tri (R.le_trans (R.add_le_add (R.add_le_add P1 P2) P3) ?_)
  -- collect: `(2B/(k'+1) + B/(w+1)(1/(k'+1) + B)) |h| ≤ |h|/(k+1)`
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (prod_K_le B k))
  exact RE.eqv [h]
    (e1 := .add (.add (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1))))
        (.abs (.var 0))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1))))
        (.abs (.var 0)))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0)))))))
    (e2 := .mul (.const ((mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) +
        mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      mq B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
        (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + mq B)))) (.abs (.var 0))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-! ## The chain rule -/

/-- The chain rule's error constant: `(1/(k₁+1))(1/(k₂+1) + B) + B/(k₂+1) ≤ 1/(k+1)`. -/
theorem comp_K_le (B k : Nat) :
    Q.Le (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + mq B) +
      mq B * invSucc (B * (2 * k + 1 + 1))) (invSucc k) := by
  have a1 : Q.Le (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + mq B))
      (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _)
      (add_nonneg (invSucc_nonneg _) (ofInt_nonneg _))
      (Q.add_le_add (invSucc_le_one _) (Q.le_refl _))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B + 1)
      (p := (B + 1) * (2 * k + 1 + 1)) (m := 2 * k + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  have a2 : Q.Le (mq B * invSucc (B * (2 * k + 1 + 1))) (invSucc (2 * k + 1)) :=
    ofInt_mul_invSucc_le (Nat.le_succ _)
  exact Q.le_trans (Q.add_le_add a1 a2) (Q.le_of_eqv (invSucc_double k))

/-- **The chain rule**: `(F ∘ K)' = (G ∘ K) · G_K`, for `F` respecting equality, `K` mapping
  `[−M, M]` into `[−M_F, M_F]`, and `G`, `G_K` bounded by `B`. With `y = K x` and
  `η = K(x+h) − K x`, the remainder is `D_F(y, η) + G(y) D_K`, and `|η| ≤ (1/(k₂+1) + B)|h|`. -/
theorem R.HasDerivOnR.comp {F G K GK : R → R} {M MF B : Nat} {ωF ωK : Nat → Nat}
    (hF : R.HasDerivOnR F G MF ωF) (hK : R.HasDerivOnR K GK M ωK)
    (hFe : ∀ a b, R.Eqv a b → R.Eqv (F a) (F b))
    (hKb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (K x)) (R.ofQ (mq MF)))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (mq MF)) → R.Le (R.abs (G y)) (R.ofQ (mq B)))
    (hGK : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (GK x)) (R.ofQ (mq B)))
    (hMF : 1 ≤ MF) :
    R.HasDerivOnR (fun x => F (K x)) (fun x => G (K x) * GK x) M
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k x h hx hh hsm
  have hB := ofInt_nonneg B
  have DK := hK _ x h hx hh (R.small_mono hsm (Nat.le_add_right _ _))
  have hw := R.small_mono hsm (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  -- `η = K(x+h) − K x` is small
  have dK : R.Eqv (K (x + h) + -K x) ((K (x + h) + -K x + -(GK x * h)) + GK x * h) :=
    RE.eqv [K (x + h), K x, GK x, h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))
        (.mul (.var 2) (.var 3))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have hη1 := R.le_of_eqv_of_le (R.abs_respects dK) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add DK (R.abs_mul_le_of hB (hGK x hx))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + mq B) := add_nonneg (invSucc_nonneg _) hB
  have hη2 : R.Le (R.abs (K (x + h) + -K x))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
        invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ cnn hw) ?_)
    · exact RE.eqv [h] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0))))
        (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B)) (.abs (.var 0))) fun v => by
        simp only [RE.ev]
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring
    · exact RE.eqv [] (e1 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B))
          (.const (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
        (e2 := .const ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
          invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl _
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
      invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (invSucc_le_one _) (Q.le_refl _))
      (invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (ofInt_le (Int.ofNat_le.2 hMF))))
  -- the remainder of `F` at `y = K x` with increment `η`
  have hy := hKb x hx
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K x) (K (x + h) + -K x) hy hηM hηs
  have eK : R.Eqv (K (x + h)) (K x + (K (x + h) + -K x)) :=
    RE.eqv [K (x + h), K x] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  have e1 := R.add_respects (R.add_respects (hFe _ _ eK) (R.eqv_refl (-F (K x))))
    (R.eqv_refl (-((G (K x) * GK x) * h)))
  have e2 : R.Eqv (F (K x + (K (x + h) + -K x)) + -F (K x) + -((G (K x) * GK x) * h))
      ((F (K x + (K (x + h) + -K x)) + -F (K x) + -(G (K x) * (K (x + h) + -K x))) +
        G (K x) * (K (x + h) + -K x + -(GK x * h))) :=
    RE.eqv [F (K x + (K (x + h) + -K x)), F (K x), G (K x), K (x + h), K x, GK x, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1)))
          (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
        (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6))))))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (invSucc_nonneg _) hη1)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hGb _ hy)) (R.mul_le_mul_ofQ hB DK)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans e1 e2))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (comp_K_le B k))
  exact RE.eqv [h]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0)))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) +
      mq B) + mq B * invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

end TDLean.Constructive
