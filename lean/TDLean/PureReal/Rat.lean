/-
  TDLean.PureReal.Rat -- **R3: the rationals with no axioms at all** (the port of
  `TDLean.Constructive.Rat`, whose laws use `Int` lemmas and `ring`, hence `propext`).

  `Q` = numerator in `Z` and a positive denominator in `Z`, not normalised. Every law is a
  statement about cross-products in `Z`:
  * **equations** close by `pring` (which unfolds `Q.Eqv` and sees through `(a + b).num`);
  * **inequalities** by one recipe: scale the hypotheses by nonnegative factors, add them, conclude
    with `Z.le_of_sum` and a `pring` identity, and cancel a positive denominator.

  Contents: `Eqv` (decidable equivalence), `Le`, `Lt`; `+ − ×`, `abs`, `ofZ`, `invSucc`, `frac`;
  congruence; the ring laws; order laws with `+` and `×`; the triangle inequality; **the
  Archimedean property with its witness** (`le_of_forall_le_add_frac`); reciprocals of rationals
  `≥ 1/(c+1)` with `|1/a − 1/b| ≤ (c+1)²|a − b|`; strict order and the gap lemma.
  Changed from the original: `|a| ≤ |num a|` (`abs_le_absnum`) replaces `|a| ≤ ⌊|a|⌋ + 1`, whose
  proof needs `Nat` division (its lemmas use `propext`); den `≥ 1` makes it valid.

  Guards: `TDLean/Audit/PureRealWave3.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZOrder

namespace TDLean.PureReal

/-- **A rational**: numerator and positive denominator in `Z`. -/
structure Q where
  num : Z
  den : Z
  pos : Z.Lt 0 den

namespace Q

theorem dnn (a : Q) : Z.Le 0 a.den := Z.le_of_lt' a.pos

def Eqv (a b : Q) : Prop := Z.Eqv (a.num * b.den) (b.num * a.den)
def Le (a b : Q) : Prop := Z.Le (a.num * b.den) (b.num * a.den)
def Lt (a b : Q) : Prop := Z.Lt (a.num * b.den) (b.num * a.den)

instance decEqv (a b : Q) : Decidable (Eqv a b) := Z.decEqv _ _
instance decLe (a b : Q) : Decidable (Le a b) := Z.decLe _ _
instance decLt (a b : Q) : Decidable (Lt a b) := Z.decLt _ _

def ofZ (k : Z) : Q := ⟨k, 1, Z.one_pos⟩
instance (n : Nat) : OfNat Q n := ⟨ofZ (Z.ofNat n)⟩

/-- `1/(n+1)`. -/
def invSucc (n : Nat) : Q := ⟨1, Z.ofNat (n + 1), Z.ofNat_succ_pos n⟩
/-- `k/(j+1)`. -/
def frac (k : Z) (j : Nat) : Q := ⟨k, Z.ofNat (j + 1), Z.ofNat_succ_pos j⟩

def add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Z.mul_pos a.pos b.pos⟩
def neg (a : Q) : Q := ⟨-a.num, a.den, a.pos⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Z.mul_pos a.pos b.pos⟩
def abs (a : Q) : Q := ⟨Z.absZ a.num, a.den, a.pos⟩

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩

/-! ### Equality -/

theorem eqv_refl' (a : Q) : Eqv a a := Z.eqv_refl _
theorem eqv_symm' {a b : Q} (h : Eqv a b) : Eqv b a := Z.eqv_symm h

theorem eqv_trans' {a b c : Q} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c :=
  Z.eqv_of_mul_eqv_mul_right (c := b.den)
    (Z.eqv_trans (show Z.Eqv (a.num * c.den * b.den) (a.num * b.den * c.den) by pring)
      (Z.eqv_trans (Z.mul_respects_left h1 c.den)
        (Z.eqv_trans (show Z.Eqv (b.num * a.den * c.den) (b.num * c.den * a.den) by pring)
          (Z.eqv_trans (Z.mul_respects_left h2 a.den)
            (show Z.Eqv (c.num * b.den * a.den) (c.num * a.den * b.den) by pring))))) b.pos

/-! ### Order -/

theorem le_refl (a : Q) : Le a a := Z.le_refl _

theorem le_of_eqv' {a b : Q} (h : Eqv a b) : Le a b := Z.le_of_eqv h

theorem le_trans {a b c : Q} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  Z.le_of_mul_le_mul_right (c := b.den)
    (Z.le_of_sum (Z.add_le_add (Z.mul_le_mul_nonneg_right h1 c.dnn) (Z.mul_le_mul_nonneg_right h2 a.dnn))
      (by pring)) b.pos

theorem le_of_eqv_of_le {a a' b : Q} (ha : Eqv a a') (h : Le a b) : Le a' b :=
  le_trans (Z.le_of_eqv (eqv_symm' ha)) h

theorem le_of_le_of_eqv {a b b' : Q} (h : Le a b) (hb : Eqv b b') : Le a b' :=
  le_trans h (Z.le_of_eqv hb)

theorem le_antisymm {a b : Q} (h1 : Le a b) (h2 : Le b a) : Eqv a b := Z.le_antisymm h1 h2

/-! ### Congruence -/

theorem add_respects {a a' b b' : Q} (ha : Eqv a a') (hb : Eqv b b') : Eqv (a + b) (a' + b') :=
  Z.eqv_of_mul_eqv_mul_right (c := 1)
    (Z.eqv_trans (show Z.Eqv ((a.num * b.den + b.num * a.den) * (a'.den * b'.den) * 1)
        ((a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den)) by pring)
      (Z.eqv_trans (Z.add_respects (Z.mul_respects_left ha _) (Z.mul_respects_left hb _)) (by pring)))
    Z.one_pos

theorem mul_respects {a a' b b' : Q} (ha : Eqv a a') (hb : Eqv b b') : Eqv (a * b) (a' * b') :=
  Z.eqv_trans (show Z.Eqv (a.num * b.num * (a'.den * b'.den)) ((a.num * a'.den) * (b.num * b'.den)) by pring)
    (Z.eqv_trans (Z.mul_respects ha hb) (by pring))

theorem neg_respects {a a' : Q} (ha : Eqv a a') : Eqv (-a) (-a') :=
  Z.eqv_trans (show Z.Eqv (-a.num * a'.den) (-(a.num * a'.den)) by pring)
    (Z.eqv_trans (Z.neg_respects ha) (by pring))

theorem sub_respects {a a' b b' : Q} (ha : Eqv a a') (hb : Eqv b b') : Eqv (a - b) (a' - b') :=
  add_respects ha (neg_respects hb)

/-! ### Ring laws -/

theorem add_comm (a b : Q) : Eqv (a + b) (b + a) := by pring
theorem add_assoc (a b c : Q) : Eqv (a + b + c) (a + (b + c)) := by pring
theorem mul_comm (a b : Q) : Eqv (a * b) (b * a) := by pring
theorem mul_assoc (a b c : Q) : Eqv (a * b * c) (a * (b * c)) := by pring
theorem mul_add (a b c : Q) : Eqv (a * (b + c)) (a * b + a * c) := by pring
theorem add_neg_self (a : Q) : Eqv (a + -a) 0 := by pring
theorem add_zero (a : Q) : Eqv (a + 0) a := by pring
theorem zero_add (a : Q) : Eqv (0 + a) a := by pring
theorem mul_one (a : Q) : Eqv (a * 1) a := by pring
theorem one_mul (a : Q) : Eqv (1 * a) a := by pring
theorem sub_add_sub (a b c d : Q) : Eqv ((a + b) - (c + d)) ((a - c) + (b - d)) := by pring
theorem neg_sub_neg (a b : Q) : Eqv (-a - -b) (-(a - b)) := by pring
theorem sub_comm (a b : Q) : Eqv (a - b) (-(b - a)) := by pring
theorem add_add_add_comm (p q r s : Q) : Eqv ((p + q) + (r + s)) ((p + r) + (q + s)) := by pring
theorem telescope (a b c d e : Q) : Eqv (a - e) (((a - b) + (b - c)) + ((c - d) + (d - e))) := by pring
theorem mul_sub_mul (a b c d : Q) : Eqv (a * b - c * d) (a * (b - d) + d * (a - c)) := by pring
theorem eq_add_sub (a b : Q) : Eqv a (b + (a - b)) := by pring
theorem sub_split (a b c : Q) : Eqv (a - c) ((a - b) + (b - c)) := by pring
theorem sub_split3 (a b c d : Q) : Eqv (a - d) ((a - b) + ((b - c) + (c - d))) := by pring
theorem ofZ_add (p q : Z) : Eqv (ofZ p + ofZ q) (ofZ (p + q)) := by pring
theorem ofZ_mul (p q : Z) : Eqv (ofZ p * ofZ q) (ofZ (p * q)) := by pring

/-- `1/(2n+2) + 1/(2n+2) = 1/(n+1)`. -/
theorem invSucc_double (n : Nat) : Eqv (invSucc (2 * n + 1) + invSucc (2 * n + 1)) (invSucc n) := by pring

/-- Bishop's transitivity bookkeeping: `2/(n+1) + 6/(j+1)`. -/
theorem six_bound (n j : Nat) :
    Eqv (((invSucc n + invSucc j) + (invSucc j + invSucc j)) +
      ((invSucc j + invSucc j) + (invSucc j + invSucc n))) (invSucc n + invSucc n + frac 6 j) := by pring

/-- Bishop's criterion bookkeeping: `2/(n+1) + 3/(j+1)`. -/
theorem crit_bound_eqv (n j : Nat) :
    Eqv ((invSucc n + invSucc j) + (invSucc j + (invSucc j + invSucc n)))
      ((invSucc n + invSucc n) + frac 3 j) := by pring

/-! ### Order and the operations -/

theorem add_le_add {a b c d : Q} (h1 : Le a b) (h2 : Le c d) : Le (a + c) (b + d) :=
  Z.le_of_sum (Z.add_le_add (Z.mul_le_mul_nonneg_right h1 (Z.mul_nonneg c.dnn d.dnn))
      (Z.mul_le_mul_nonneg_right h2 (Z.mul_nonneg a.dnn b.dnn))) (by pring)

theorem num_nonneg_of_le {a : Q} (h : Le 0 a) : Z.Le 0 a.num :=
  Z.le_respects (by pring) (by pring) h

theorem le_of_num_nonneg {a : Q} (h : Z.Le 0 a.num) : Le 0 a :=
  Z.le_respects (by pring) (by pring) h

theorem add_nonneg {a b : Q} (ha : Le 0 a) (hb : Le 0 b) : Le 0 (a + b) :=
  le_of_eqv_of_le (show Eqv (0 + 0) 0 by pring) (add_le_add ha hb)

theorem le_add_of_nonneg_right {a b : Q} (hb : Le 0 b) : Le a (a + b) :=
  le_of_eqv_of_le (add_zero a) (add_le_add (le_refl a) hb)

theorem le_add_of_nonneg_left {a b : Q} (ha : Le 0 a) : Le b (a + b) :=
  le_of_le_of_eqv (le_add_of_nonneg_right ha) (add_comm b a)

theorem le_add_of_le {a b c : Q} (h : Le a b) (hc : Le 0 c) : Le a (b + c) :=
  le_trans h (le_add_of_nonneg_right hc)

/-- `0 ≤ a ≤ b`, `0 ≤ c ≤ d` give `ac ≤ bd`. -/
theorem mul_le_mul {a b c d : Q} (ha : Le 0 a) (hab : Le a b) (hc : Le 0 c) (hcd : Le c d) :
    Le (a * c) (b * d) := by
  have ha' := num_nonneg_of_le ha
  have hc' := num_nonneg_of_le hc
  have hb' := num_nonneg_of_le (le_trans ha hab)
  -- `a.num·c.num·(b.den·d.den) ≤ b.num·a.den·(c.num·d.den) ≤ b.num·a.den·(d.num·c.den)`
  have s1 := Z.mul_le_mul_nonneg_right hab (Z.mul_nonneg hc' d.dnn)
  have s2 := Z.mul_le_mul_nonneg_left hcd (Z.mul_nonneg hb' a.dnn)
  exact Z.le_trans (Z.le_of_eqv (show Z.Eqv (a.num * c.num * (b.den * d.den))
      (a.num * b.den * (c.num * d.den)) by pring))
    (Z.le_trans s1 (Z.le_trans (Z.le_of_eqv (show Z.Eqv (b.num * a.den * (c.num * d.den))
      (b.num * a.den * (c.num * d.den)) by pring)) (Z.le_trans s2 (Z.le_of_eqv (by pring)))))

theorem le_of_add_le_add_right {u b w : Q} (h : Le (u + w) (b + w)) : Le u b :=
  Z.le_of_mul_le_mul_right (c := w.den * w.den)
    (Z.le_cancel_add (x := u.num * b.den * (w.den * w.den)) (y := b.num * u.den * (w.den * w.den))
      (c := w.num * u.den * b.den * w.den) (Z.le_respects (by pring) (by pring) h)) (Z.mul_pos w.pos w.pos)

/-! ### Small rationals -/

theorem invSucc_nonneg (n : Nat) : Le 0 (invSucc n) :=
  le_of_num_nonneg (Z.ofNat_nonneg 1)

theorem invSucc_pos (n : Nat) : Lt 0 (invSucc n) :=
  Z.lt_respects (by pring) (by pring) (Z.ofNat_succ_pos 0)

theorem invSucc_le_one (n : Nat) : Le (invSucc n) 1 := by
  show Z.Le (1 * 1) (Z.ofNat 1 * Z.ofNat (n + 1))
  exact Z.le_of_sum (A := 0) (B := Z.ofNat n) (Z.ofNat_nonneg n) (by pring)

theorem invSucc_anti {i j : Nat} (h : i ≤ j) : Le (invSucc j) (invSucc i) := by
  show Z.Le (1 * Z.ofNat (i + 1)) (1 * Z.ofNat (j + 1))
  have w := TDLean.Factor.Pure.add_sub_of_le' h
  generalize j - i = k at w
  subst w
  exact Z.le_of_sum (A := 0) (B := Z.ofNat k) (Z.ofNat_nonneg k) (by pring)

theorem frac_le_frac {k l : Z} (h : Z.Le k l) (r : Nat) : Le (frac k r) (frac l r) :=
  Z.mul_le_mul_nonneg_right h (Z.ofNat_nonneg _)

theorem ofZ_le {p q : Z} (h : Z.Le p q) : Le (ofZ p) (ofZ q) :=
  Z.le_respects (by pring) (by pring) h

theorem ofNat_nonneg (S : Nat) : Le 0 (ofZ (Z.ofNat S)) := ofZ_le (Z.ofNat_nonneg S)

/-- `S · 1/(p+1) ≤ 1/(m+1)` when `S (m+1) ≤ p + 1`. -/
theorem ofNat_mul_invSucc_le {S p m : Nat} (h : S * (m + 1) ≤ p + 1) :
    Le (ofZ (Z.ofNat S) * invSucc p) (invSucc m) := by
  have w := TDLean.Factor.Pure.add_sub_of_le' h
  generalize p + 1 - S * (m + 1) = k at w
  show Z.Le (Z.ofNat S * 1 * Z.ofNat (m + 1)) (1 * (1 * Z.ofNat (p + 1)))
  rw [← w]
  exact Z.le_of_sum (A := 0) (B := Z.ofNat k) (Z.ofNat_nonneg k) (by
    show Z.Eqv _ (Z.ofNat S * 1 * Z.ofNat (m + 1) + Z.ofNat k)
    exact Z.eqv_trans (show Z.Eqv (1 * (1 * Z.ofNat (S * (m + 1) + k)) + 0)
      (Z.ofNat (S * (m + 1)) + Z.ofNat k) by pring)
      (Z.add_respects (Z.ofNat_mul S (m + 1) |> fun e => Z.eqv_trans e (by pring)) (Z.eqv_refl _)))

/-! ### Absolute value -/

theorem abs_nonneg (a : Q) : Le 0 (abs a) := le_of_num_nonneg (Z.absZ_nonneg _)

/-- **The triangle inequality.** -/
theorem abs_add_le (a b : Q) : Le (abs (a + b)) (abs a + abs b) := by
  have e1 : Z.Eqv (Z.absZ (a.num * b.den)) (Z.absZ a.num * b.den) :=
    Z.eqv_trans (Z.absZ_mul _ _) (Z.mul_respects (Z.eqv_refl _) (Z.absZ_of_nonneg b.dnn))
  have e2 : Z.Eqv (Z.absZ (b.num * a.den)) (Z.absZ b.num * a.den) :=
    Z.eqv_trans (Z.absZ_mul _ _) (Z.mul_respects (Z.eqv_refl _) (Z.absZ_of_nonneg a.dnn))
  have t := Z.le_respects (Z.eqv_refl _) (Z.add_respects e1 e2) (Z.absZ_add_le (a.num * b.den) (b.num * a.den))
  exact Z.mul_le_mul_nonneg_right t (Z.mul_nonneg a.dnn b.dnn)

theorem abs_respects {a a' : Q} (h : Eqv a a') : Eqv (abs a) (abs a') := by
  have e := Z.absZ_respects h
  exact Z.eqv_trans (Z.eqv_trans (Z.mul_respects (Z.eqv_refl _) (Z.eqv_symm (Z.absZ_of_nonneg a'.dnn)))
    (Z.eqv_symm (Z.absZ_mul _ _))) (Z.eqv_trans e (Z.eqv_trans (Z.absZ_mul _ _)
      (Z.mul_respects (Z.eqv_refl _) (Z.absZ_of_nonneg a.dnn))))

theorem abs_neg (a : Q) : Eqv (abs (-a)) (abs a) :=
  Z.mul_respects_left (Z.absZ_neg a.num) a.den

theorem abs_mul (a b : Q) : Eqv (abs (a * b)) (abs a * abs b) :=
  Z.mul_respects_left (Z.absZ_mul a.num b.num) _

theorem abs_sub_self_le {a q : Q} (hq : Le 0 q) : Le (abs (a - a)) q := by
  have z : Z.Eqv (a.num * a.den + -a.num * a.den) 0 := by pring
  have e : Z.Eqv (Z.absZ (a.num * a.den + -a.num * a.den)) 0 :=
    Z.eqv_trans (Z.absZ_respects z) (by show Z.Eqv (Z.absZ 0) 0; exact Z.eqv_refl _)
  show Z.Le (Z.absZ (a.num * a.den + -a.num * a.den) * q.den) (q.num * (a.den * a.den))
  exact Z.le_respects (Z.eqv_trans (show Z.Eqv 0 (0 * q.den) by pring) (Z.mul_respects_left (Z.eqv_symm e) _))
    (by pring) (Z.mul_nonneg (num_nonneg_of_le hq) (Z.mul_nonneg a.dnn a.dnn))

/-- `|a| ≤ |num a|` (the denominator is at least `1`). -/
theorem abs_le_absnum (a : Q) : Le (abs a) (ofZ (Z.absZ a.num)) := by
  show Z.Le (Z.absZ a.num * 1) (Z.absZ a.num * a.den)
  have h1 : Z.Le 1 a.den := by
    have h : Z.Lt 0 a.den := a.pos
    have h' : 0 + a.den.n < a.den.p + 0 := h
    show 1 + a.den.n ≤ a.den.p + 0
    rw [Nat.zero_add] at h'
    rw [Nat.add_comm]
    exact h'
  exact Z.mul_le_mul_nonneg_left h1 (Z.absZ_nonneg _)

/-- Two one-sided bounds give a bound on `|a − b|`. -/
theorem abs_sub_le_of {a b c : Q} (h1 : Le a (b + c)) (h2 : Le b (a + c)) : Le (abs (a - b)) c := by
  -- `X = a.num·b.den − b.num·a.den`; `X·c.den ≤ c.num·a.den·b.den` and the same for `−X`.
  have u1 : Z.Le ((a.num * b.den + -b.num * a.den) * c.den) (c.num * (a.den * b.den)) :=
    Z.le_of_mul_le_mul_right (c := a.den)
      (Z.le_of_sum (Z.mul_le_mul_nonneg_right h1 a.dnn) (by pring)) a.pos
  have u2 : Z.Le (-(a.num * b.den + -b.num * a.den) * c.den) (c.num * (a.den * b.den)) :=
    Z.le_of_mul_le_mul_right (c := b.den)
      (Z.le_of_sum (Z.mul_le_mul_nonneg_right h2 b.dnn) (by pring)) b.pos
  show Z.Le (Z.absZ (a.num * b.den + -b.num * a.den) * c.den) (c.num * (a.den * b.den))
  cases Z.absZ_cases (a.num * b.den + -b.num * a.den) with
  | inl h => exact Z.le_respects (Z.mul_respects_left (Z.eqv_symm h.2) _) (Z.eqv_refl _) u1
  | inr h => exact Z.le_respects (Z.mul_respects_left (Z.eqv_symm h.2) _) (Z.eqv_refl _) u2

/-- `|a − b| ≤ e` gives `a ≤ b + e`. -/
theorem le_add_of_abs_sub_le {a b e : Q} (h : Le (abs (a - b)) e) : Le a (b + e) := by
  have hX := Z.le_absZ (a.num * b.den + -b.num * a.den)
  have s := Z.le_trans (Z.mul_le_mul_nonneg_right hX e.dnn) h
  exact Z.le_of_mul_le_mul_right (c := b.den)
    (Z.le_of_sum (Z.mul_le_mul_nonneg_right s b.dnn) (by pring)) b.pos

/-! ### The Archimedean property, with its witness -/

theorem one_le_of_pos {x : Z} (h : Z.Lt 0 x) : Z.Le 1 x := by
  have h' : 0 + x.n < x.p + 0 := h
  show 1 + x.n ≤ x.p + 0
  rw [Nat.zero_add] at h'
  rw [Nat.add_comm]
  exact h'

/-- **Archimedes**: if `a ≤ b + 6/(j+1)` for every `j`, then `a ≤ b` (otherwise
`j = |6 · a.den · b.den|` contradicts it). -/
theorem le_of_forall_le_add_frac {a b : Q} (h : ∀ j, Le a (b + frac 6 j)) : Le a b :=
  match decLe a b with
  | isTrue hle => hle
  | isFalse hgt => by
    exfalso
    -- `D = a.num·B − b.num·A ≥ 1`, `A = a.den`, `B = b.den`.
    have hD : Z.Le 1 (a.num * b.den - b.num * a.den) := one_le_of_pos (Z.pos_sub (Z.lt_of_not_le hgt))
    have hJ : Z.Eqv (Z.ofNat (Z.natAbs (6 * a.den * b.den) + 1)) (6 * a.den * b.den + 1) :=
      Z.eqv_trans (show Z.Eqv (Z.ofNat (Z.natAbs (6 * a.den * b.den) + 1))
          (Z.ofNat (Z.natAbs (6 * a.den * b.den)) + 1) by pring)
        (Z.add_respects (Z.absZ_of_nonneg (Z.mul_nonneg (Z.mul_nonneg (Z.ofNat_nonneg 6) a.dnn) b.dnn))
          (Z.eqv_refl _))
    have hj := h (Z.natAbs (6 * a.den * b.den))
    -- `hj`: `a.num·(B·(6AB+1)) ≤ (b.num·(6AB+1) + 6B)·A`, so `D·(6AB+1) ≤ 6AB`.
    have hj' : Z.Le (a.num * (b.den * (6 * a.den * b.den + 1)))
        ((b.num * (6 * a.den * b.den + 1) + 6 * b.den) * a.den) :=
      Z.le_respects (Z.mul_respects (Z.eqv_refl _) (Z.mul_respects (Z.eqv_refl _) hJ))
        (Z.mul_respects_left (Z.add_respects (Z.mul_respects (Z.eqv_refl _) hJ) (Z.eqv_refl _)) _) hj
    have hmain : Z.Le ((a.num * b.den - b.num * a.den) * (6 * a.den * b.den + 1)) (6 * a.den * b.den) :=
      Z.le_of_sum hj' (by pring)
    have hmul : Z.Le (1 * (6 * a.den * b.den + 1)) ((a.num * b.den - b.num * a.den) * (6 * a.den * b.den + 1)) :=
      Z.mul_le_mul_nonneg_right hD (Z.le_trans (Z.mul_nonneg (Z.mul_nonneg (Z.ofNat_nonneg 6) a.dnn) b.dnn)
        (Z.le_of_sum (A := 0) (B := 1) (Z.ofNat_nonneg 1) (by pring)))
    have bad := Z.le_trans hmul hmain
    exact Z.not_lt_of_le bad (Z.lt_of_sum (A := 0) (B := 1) Z.one_pos (by pring))

/-! ### Reciprocals -/

/-- `1/a` for `a` with positive numerator. -/
def inv (a : Q) (h : Z.Lt 0 a.num) : Q := ⟨a.den, a.num, h⟩

theorem num_pos_of_ge {a : Q} {c : Nat} (h : Le (invSucc c) a) : Z.Lt 0 a.num :=
  match Z.decLt 0 a.num with
  | isTrue h' => h'
  | isFalse h' => by
    exfalso
    have hn : Z.Le a.num 0 := Z.le_of_not_lt h'
    have s := Z.mul_le_mul_nonneg_right hn (Z.ofNat_nonneg (c + 1))
    -- `0 < 1·a.den ≤ a.num·(c+1) ≤ 0`
    have h1 : Z.Lt 0 (1 * a.den) := Z.lt_respects (Z.eqv_refl _) (by pring) a.pos
    exact Z.not_lt_of_le (Z.le_trans h (Z.le_trans s (Z.le_of_eqv (by pring)))) h1

/-- `a ≥ 1/(c+1)` in integer form: `a.den ≤ (c+1)·a.num`. -/
theorem den_le_of_ge {a : Q} {c : Nat} (h : Le (invSucc c) a) : Z.Le a.den (Z.ofNat (c + 1) * a.num) :=
  Z.le_respects (by pring) (by pring) h

/-- **`|1/a − 1/b| ≤ (c+1)²|a − b|`** when `a, b ≥ 1/(c+1)`. -/
theorem inv_sub_le {a b : Q} {c : Nat} (ha : Le (invSucc c) a) (hb : Le (invSucc c) b) :
    Le (abs (inv a (num_pos_of_ge ha) - inv b (num_pos_of_ge hb)))
      (ofZ (Z.ofNat ((c + 1) * (c + 1))) * abs (a - b)) := by
  have pa := num_pos_of_ge ha
  have pb := num_pos_of_ge hb
  -- `a.den·b.den ≤ (c+1)²·a.num·b.num`
  have hab : Z.Le (a.den * b.den) (Z.ofNat (c + 1) * a.num * (Z.ofNat (c + 1) * b.num)) :=
    Z.le_trans (Z.mul_le_mul_nonneg_right (den_le_of_ge ha) b.dnn)
      (Z.mul_le_mul_nonneg_left (den_le_of_ge hb) (Z.mul_nonneg (Z.ofNat_nonneg _) (Z.le_of_lt' pa)))
  -- the two numerators are negatives of each other
  have e : Z.Eqv (Z.absZ (a.den * b.num + -b.den * a.num)) (Z.absZ (a.num * b.den + -b.num * a.den)) :=
    Z.eqv_trans (Z.absZ_respects (show Z.Eqv _ (-(a.num * b.den + -b.num * a.den)) by pring)) (Z.absZ_neg _)
  have W0 := Z.absZ_nonneg (a.num * b.den + -b.num * a.den)
  show Z.Le (Z.absZ (a.den * b.num + -b.den * a.num) * (1 * (a.den * b.den)))
    (Z.ofNat ((c + 1) * (c + 1)) * Z.absZ (a.num * b.den + -b.num * a.den) * (a.num * b.num))
  refine Z.le_respects (Z.mul_respects (Z.eqv_symm e) (by pring)) (by
    show Z.Eqv (Z.absZ (a.num * b.den + -b.num * a.den) * (Z.ofNat (c + 1) * a.num * (Z.ofNat (c + 1) * b.num))) _
    exact Z.eqv_trans (show Z.Eqv _ (Z.ofNat (c + 1) * Z.ofNat (c + 1) * Z.absZ (a.num * b.den + -b.num * a.den)
        * (a.num * b.num)) by pring)
      (Z.mul_respects_left (Z.mul_respects_left (Z.ofNat_mul (c + 1) (c + 1) |> Z.eqv_symm) _) _))
    (Z.mul_le_mul_nonneg_left hab W0)

theorem mul_inv_sub_one (a b : Q) (h : Z.Lt 0 b.num) : Eqv (a * inv b h - 1) ((a - b) * inv b h) := by pring

/-- `|1/b| ≤ c + 1` when `b ≥ 1/(c+1)`. -/
theorem abs_inv_le {b : Q} {c : Nat} (hb : Le (invSucc c) b) :
    Le (abs (inv b (num_pos_of_ge hb))) (ofZ (Z.ofNat (c + 1))) := by
  show Z.Le (Z.absZ b.den * 1) (Z.ofNat (c + 1) * b.num)
  exact Z.le_trans (Z.le_of_eqv (Z.eqv_trans (Z.mul_respects_left (Z.absZ_of_nonneg b.dnn) 1) (by pring)))
    (den_le_of_ge hb)

/-! ### Strict order -/

theorem lt_irrefl (a : Q) : ¬ Lt a a := Z.lt_irrefl _

theorem le_of_lt {a b : Q} (h : Lt a b) : Le a b := Z.le_of_lt' h

theorem lt_of_le_of_lt {a b c : Q} (h1 : Le a b) (h2 : Lt b c) : Lt a c :=
  Z.lt_of_mul_lt_mul_right (c := b.den)
    (Z.lt_of_le_of_lt (Z.le_of_eqv (by pring)) (Z.lt_of_le_of_lt (Z.mul_le_mul_nonneg_right h1 c.dnn)
      (Z.lt_of_le_of_lt (Z.le_of_eqv (by pring)) (Z.lt_of_lt_of_le (Z.mul_lt_mul_pos_right h2 a.pos)
        (Z.le_of_eqv (show Z.Eqv (c.num * b.den * a.den) (c.num * a.den * b.den) by pring))))))
    b.dnn

theorem lt_of_lt_of_le {a b c : Q} (h1 : Lt a b) (h2 : Le b c) : Lt a c :=
  Z.lt_of_mul_lt_mul_right (c := b.den)
    (Z.lt_of_le_of_lt (Z.le_of_eqv (by pring)) (Z.lt_of_lt_of_le (Z.mul_lt_mul_pos_right h1 c.pos)
      (Z.le_trans (Z.le_of_eqv (by pring)) (Z.le_trans (Z.mul_le_mul_nonneg_right h2 a.dnn)
        (Z.le_of_eqv (show Z.Eqv (c.num * b.den * a.den) (c.num * a.den * b.den) by pring))))))
    b.dnn

theorem not_lt_of_le {a b : Q} (h : Le a b) : ¬ Lt b a := Z.not_lt_of_le h

theorem lt_of_not_le {a b : Q} (h : ¬ Le a b) : Lt b a := Z.lt_of_not_le h

theorem le_of_not_lt {a b : Q} (h : ¬ Lt a b) : Le b a := Z.le_of_not_lt h

theorem add_lt_add_of_lt_of_le {a b c d : Q} (h1 : Lt a b) (h2 : Le c d) : Lt (a + c) (b + d) :=
  Z.lt_of_sum (Z.add_lt_add_of_lt_of_le (Z.mul_lt_mul_pos_right h1 (Z.mul_pos c.pos d.pos))
      (Z.mul_le_mul_nonneg_right h2 (Z.mul_nonneg a.dnn b.dnn))) (by pring)

theorem lt_of_add_lt_add_right {u b w : Q} (h : Lt (u + w) (b + w)) : Lt u b :=
  Z.lt_of_mul_lt_mul_right (c := w.den * w.den)
    (Z.lt_cancel_add (x := u.num * b.den * (w.den * w.den)) (y := b.num * u.den * (w.den * w.den))
      (c := w.num * u.den * b.den * w.den) (Z.lt_respects (by pring) (by pring) h)) (Z.mul_nonneg w.dnn w.dnn)

theorem lt_of_double_lt {a b : Q} (h : Lt (a + a) (b + b)) : Lt a b :=
  Z.lt_of_mul_lt_mul_right (c := a.den * b.den * 2)
    (Z.lt_respects (by pring) (by pring) h)
    (Z.mul_nonneg (Z.mul_nonneg a.dnn b.dnn) (Z.ofNat_nonneg 2))

theorem invSucc_lt_double (n : Nat) : Lt (invSucc n) (invSucc n + invSucc n) := by
  show Z.Lt (1 * (Z.ofNat (n + 1) * Z.ofNat (n + 1)))
    ((1 * Z.ofNat (n + 1) + 1 * Z.ofNat (n + 1)) * Z.ofNat (n + 1))
  exact Z.lt_of_sum (Z.mul_pos (Z.ofNat_succ_pos n) (Z.ofNat_succ_pos n)) (by pring)

/-- **The gap**: if `W < Y` then `W + 6/(m+1) < Y` for `m = |6 · W.den · Y.den|`. -/
theorem gap_frac {W Y : Q} (h : Lt W Y) : Lt (W + frac 6 (Z.natAbs (6 * W.den * Y.den))) Y := by
  have hD : Z.Le 1 (Y.num * W.den - W.num * Y.den) := one_le_of_pos (Z.pos_sub h)
  have hJ : Z.Eqv (Z.ofNat (Z.natAbs (6 * W.den * Y.den) + 1)) (6 * W.den * Y.den + 1) :=
    Z.eqv_trans (show Z.Eqv (Z.ofNat (Z.natAbs (6 * W.den * Y.den) + 1))
        (Z.ofNat (Z.natAbs (6 * W.den * Y.den)) + 1) by pring)
      (Z.add_respects (Z.absZ_of_nonneg (Z.mul_nonneg (Z.mul_nonneg (Z.ofNat_nonneg 6) W.dnn) Y.dnn))
        (Z.eqv_refl _))
  have h6 : Z.Le 0 (6 * W.den * Y.den) := Z.mul_nonneg (Z.mul_nonneg (Z.ofNat_nonneg 6) W.dnn) Y.dnn
  have hmul : Z.Le (1 * (6 * W.den * Y.den + 1)) ((Y.num * W.den - W.num * Y.den) * (6 * W.den * Y.den + 1)) :=
    Z.mul_le_mul_nonneg_right hD (Z.le_trans h6 (Z.le_of_sum (A := 0) (B := 1) (Z.ofNat_nonneg 1) (by pring)))
  -- `(W.num·(6AB+1) + 6A)·B < Y.num·A·(6AB+1)` with `A = W.den`, `B = Y.den`
  have key : Z.Lt ((W.num * (6 * W.den * Y.den + 1) + 6 * W.den) * Y.den)
      (Y.num * (W.den * (6 * W.den * Y.den + 1))) :=
    Z.lt_of_sum (A := 1 * (6 * W.den * Y.den + 1) + 0)
      (B := (Y.num * W.den - W.num * Y.den) * (6 * W.den * Y.den + 1) + 1)
      (Z.lt_of_le_of_lt (Z.add_le_add hmul (Z.le_refl 0))
        (Z.lt_of_sum (A := 0) (B := 1) Z.one_pos (by pring))) (by pring)
  exact Z.lt_respects
    (Z.mul_respects_left (Z.add_respects (Z.mul_respects (Z.eqv_refl _) (Z.eqv_symm hJ)) (Z.eqv_refl _)) _)
    (Z.mul_respects (Z.eqv_refl _) (Z.mul_respects (Z.eqv_refl _) (Z.eqv_symm hJ))) key

end Q

end TDLean.PureReal
