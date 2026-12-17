/-
  TDLean.Constructive.Rat -- rationals by explicit data, without `Classical.choice`.

  First rung of the constructive ladder toward analysis (LEDGER §2, TDLean/Constructive/README.md).
  Lean core's `Rat` cannot be used: its multiplication `Rat.instMul` depends on `Classical.choice`.
  A rational here is a numerator in `ℤ` and a positive denominator in `ℕ`, NOT normalised;
      equality is
  the cross-multiplication relation `Eqv`, a setoid, with no quotient type. Everything a later layer
  needs is decidable (`Eqv`, `≤`, `<`) and every operation is computable.

  Tactics: `iring` (`TDLean/Core/Ring.lean`, a reflective ring normaliser on `ℤ`/`ℕ` with no
  Mathlib) and `omega`; both produce choice-free proofs. No Mathlib is imported. The guards in
  `TDLean/Audit/ConstructiveWave1.lean` assert that nothing here uses `Classical.choice`.
-/
import TDLean.Core.Ring

namespace TDLean.Constructive

/-- A rational number `num / den` with `den > 0`, not normalised. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

theorem den_pos_int (a : Q) : (0 : Int) < a.den := Int.ofNat_lt.2 a.den_pos

theorem den_ne_zero_int (a : Q) : (a.den : Int) ≠ 0 := Int.ne_of_gt a.den_pos_int

/-! ## Equality, order, and their decision procedures -/

/-- `a = b` as rationals: `a.num · b.den = b.num · a.den`. -/
def Eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- `a ≤ b`: `a.num · b.den ≤ b.num · a.den` (denominators are positive). -/
def Le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

/-- `a < b`. -/
def Lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance (a b : Q) : Decidable (Eqv a b) := Int.decEq _ _
instance (a b : Q) : Decidable (Le a b) := Int.decLe _ _
instance (a b : Q) : Decidable (Lt a b) := Int.decLt _ _

theorem eqv_refl (a : Q) : Eqv a a := rfl

theorem eqv_symm {a b : Q} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h₁ : Eqv a b) (h₂ : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  apply Int.eq_of_mul_eq_mul_right b.den_ne_zero_int
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ = (b.num * a.den) * c.den := by rw [h₁]
    _ = (b.num * c.den) * a.den := by iring
    _ = (c.num * b.den) * a.den := by rw [h₂]
    _ = c.num * a.den * b.den := by iring

theorem le_refl (a : Q) : Le a a := Int.le_refl _

theorem le_trans {a b c : Q} (h₁ : Le a b) (h₂ : Le b c) : Le a c := by
  unfold Le at *
  apply Int.le_of_mul_le_mul_right _ b.den_pos_int
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt c.den_pos_int)
    _ = (b.num * c.den) * a.den := by iring
    _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt a.den_pos_int)
    _ = c.num * a.den * b.den := by iring

/-- `≤` respects equality. -/
theorem le_of_eqv_of_le {a a' b : Q} (ha : Eqv a a') (h : Le a b) : Le a' b := by
  unfold Le Eqv at *
  apply Int.le_of_mul_le_mul_right _ a.den_pos_int
  calc a'.num * b.den * a.den = (a'.num * a.den) * b.den := by iring
    _ = (a.num * a'.den) * b.den := by rw [ha]
    _ = (a.num * b.den) * a'.den := by iring
    _ ≤ (b.num * a.den) * a'.den := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt a'.den_pos_int)
    _ = b.num * a'.den * a.den := by iring

theorem le_of_le_of_eqv {a b b' : Q} (h : Le a b) (hb : Eqv b b') : Le a b' := by
  unfold Le Eqv at *
  apply Int.le_of_mul_le_mul_right _ b.den_pos_int
  calc a.num * b'.den * b.den = (a.num * b.den) * b'.den := by iring
    _ ≤ (b.num * a.den) * b'.den := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt b'.den_pos_int)
    _ = (b.num * b'.den) * a.den := by iring
    _ = (b'.num * b.den) * a.den := by rw [hb]
    _ = b'.num * a.den * b.den := by iring

/-! ## Operations -/

/-- `n` as a rational. -/
def ofInt (n : Int) : Q := ⟨n, 1, Nat.one_pos⟩

instance (n : Nat) : OfNat Q n := ⟨ofInt n⟩

/-- `1 / (n + 1)`. -/
def invSucc (n : Nat) : Q := ⟨1, n + 1, Nat.succ_pos n⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩

@[simp] theorem add_num (a b : Q) : (a + b).num = a.num * b.den + b.num * a.den := rfl
@[simp] theorem add_den (a b : Q) : (a + b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : Q) : (a * b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : Q) : (a * b).den = a.den * b.den := rfl
@[simp] theorem neg_num (a : Q) : (-a).num = -a.num := rfl
@[simp] theorem neg_den (a : Q) : (-a).den = a.den := rfl

/-! ## The operations respect equality, and the field laws hold up to it -/

theorem add_respects {a a' b b' : Q} (ha : Eqv a a') (hb : Eqv b b') : Eqv (a + b) (a' + b') := by
  unfold Eqv at *
  simp only [add_num, add_den, Int.natCast_mul]
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * b.den * b'.den + (b.num * b'.den) * a.den * a'.den := by iring
    _ = (a'.num * a.den) * b.den * b'.den + (b'.num * b.den) * a.den * a'.den := by rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by iring

theorem mul_respects {a a' b b' : Q} (ha : Eqv a a') (hb : Eqv b b') : Eqv (a * b) (a' * b') := by
  unfold Eqv at *
  simp only [mul_num, mul_den, Int.natCast_mul]
  calc a.num * b.num * (a'.den * b'.den) = (a.num * a'.den) * (b.num * b'.den) := by iring
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (a.den * b.den) := by iring

theorem neg_respects {a a' : Q} (ha : Eqv a a') : Eqv (-a) (-a') := by
  unfold Eqv at *; simp only [neg_num, neg_den]; rw [Int.neg_mul, Int.neg_mul, ha]

theorem add_comm (a b : Q) : Eqv (a + b) (b + a) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem add_assoc (a b c : Q) : Eqv (a + b + c) (a + (b + c)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem mul_comm (a b : Q) : Eqv (a * b) (b * a) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem mul_assoc (a b c : Q) : Eqv (a * b * c) (a * (b * c)) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem mul_add (a b c : Q) : Eqv (a * (b + c)) (a * b + a * c) := by
  unfold Eqv; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; iring

theorem add_neg_self (a : Q) : Eqv (a + -a) 0 := by
  unfold Eqv; simp only [add_num, add_den, neg_num, neg_den]
  change (a.num * a.den + -a.num * a.den) * 1 = 0 * ((a.den * a.den : Nat) : Int)
  iring

/-! ## Order and absolute value -/

theorem add_le_add {a b c d : Q} (h₁ : Le a b) (h₂ : Le c d) : Le (a + c) (b + d) := by
  unfold Le at *
  simp only [add_num, add_den, Int.natCast_mul]
  have hb := b.den_pos_int; have hd := d.den_pos_int; have ha := a.den_pos_int
  have hc := c.den_pos_int
  have e₁ := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt (Int.mul_pos hc hd))
  have e₂ := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt (Int.mul_pos ha hb))
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by iring
    _ ≤ b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := Int.add_le_add e₁ e₂
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by iring

theorem abs_num (a : Q) : (abs a).num = (a.num.natAbs : Int) := rfl
theorem abs_den (a : Q) : (abs a).den = a.den := rfl

theorem abs_nonneg (a : Q) : Le 0 (abs a) := by
  unfold Le; change 0 * (a.den : Int) ≤ (a.num.natAbs : Int) * 1
  rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg _

/-- **Triangle inequality.** -/
theorem abs_add_le (a b : Q) : Le (abs (a + b)) (abs a + abs b) := by
  unfold Le
  simp only [add_num, add_den, abs_num, abs_den, Int.natCast_mul]
  have hna : ((a.num * (b.den : Int)).natAbs : Int) = (a.num.natAbs : Int) * b.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have hnb : ((b.num * (a.den : Int)).natAbs : Int) = (b.num.natAbs : Int) * a.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have tri : ((a.num * b.den + b.num * a.den).natAbs : Int) ≤
      (a.num.natAbs : Int) * b.den + (b.num.natAbs : Int) * a.den := by
    rw [← hna, ← hnb]; exact Int.ofNat_le.2 (Int.natAbs_add_le _ _)
  have hd : (0 : Int) ≤ (a.den : Int) * b.den := Int.le_of_lt (Int.mul_pos a.den_pos_int
      b.den_pos_int)
  exact Int.mul_le_mul_of_nonneg_right tri hd

/-! ## Lemmas for the reals layer -/

@[simp] theorem sub_def (a b : Q) : a - b = a + -b := rfl

theorem abs_respects {a a' : Q} (h : Eqv a a') : Eqv (abs a) (abs a') := by
  unfold Eqv at *
  change (a.num.natAbs : Int) * a'.den = (a'.num.natAbs : Int) * a.den
  have e1 : ((a.num * a'.den).natAbs : Int) = (a.num.natAbs : Int) * a'.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have e2 : ((a'.num * a.den).natAbs : Int) = (a'.num.natAbs : Int) * a.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  rw [← e1, ← e2, h]

theorem abs_neg (a : Q) : Eqv (abs (-a)) (abs a) := by
  unfold Eqv
  change ((-a.num).natAbs : Int) * a.den = (a.num.natAbs : Int) * a.den
  rw [Int.natAbs_neg]

/-- `(a + b) − (c + d) = (a − c) + (b − d)`. -/
theorem sub_add_sub (a b c d : Q) : Eqv ((a + b) - (c + d)) ((a - c) + (b - d)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- `(−a) − (−b) = −(a − b)`. -/
theorem neg_sub_neg (a b : Q) : Eqv (-a - -b) (-(a - b)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- `a − b = −(b − a)`. -/
theorem sub_comm (a b : Q) : Eqv (a - b) (-(b - a)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- `(p + q) + (r + s) = (p + r) + (q + s)`. -/
theorem add_add_add_comm (p q r s : Q) : Eqv ((p + q) + (r + s)) ((p + r) + (q + s)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- `1/(2n+2) + 1/(2n+2) = 1/(n+1)`: why `add` reads its inputs at index `2n+1`. -/
theorem invSucc_double (n : Nat) : Eqv (invSucc (2 * n + 1) + invSucc (2 * n + 1)) (invSucc n) := by
  unfold Eqv; simp only [add_num, add_den]
  change (1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * n + 1 + 1 : Nat) : Int)) * ((n + 1 : Nat)
      : Int) =
    1 * (((2 * n + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int)
  push_cast; iring

/-- `a − a = 0` up to equality, so `|a − a| ≤ q` for any `q ≥ 0`. -/
theorem abs_sub_self_le {a q : Q} (hq : Le 0 q) : Le (abs (a - a)) q := by
  unfold Le at *
  change ((a.num * a.den + -a.num * a.den).natAbs : Int) * q.den ≤ q.num * ((a.den * a.den : Nat)
      : Int)
  have e : a.num * a.den + -a.num * a.den = 0 := by iring
  rw [e, Int.natAbs_zero, Int.natCast_zero, Int.zero_mul]
  have hq' : 0 ≤ q.num := by
    have := hq; simp only [] at this
    change 0 ≤ q.num
    have h1 : (0 : Int) * q.den ≤ q.num * 1 := this
    rw [Int.zero_mul, Int.mul_one] at h1; exact h1
  exact Int.mul_nonneg hq' (Int.natCast_nonneg _)

theorem invSucc_nonneg (n : Nat) : Le 0 (invSucc n) := by
  unfold Le; change (0 : Int) * ((n + 1 : Nat) : Int) ≤ 1 * 1; rw [Int.zero_mul]; decide

theorem add_nonneg {a b : Q} (ha : Le 0 a) (hb : Le 0 b) : Le 0 (a + b) := by
  have := add_le_add ha hb
  exact le_of_eqv_of_le (b := a + b) (a := 0 + 0) (by unfold Eqv; rfl) this

/-- `k / (j + 1)`. -/
def frac (k : Int) (j : Nat) : Q := ⟨k, j + 1, Nat.succ_pos j⟩

/-- **Archimedean property**, with the witness computed: if `a ≤ b + 6/(j+1)` for every `j`, then
  `a ≤ b` (otherwise `j = 6 · a.den · b.den` contradicts it). -/
theorem le_of_forall_le_add_frac {a b : Q} (h : ∀ j, Le a (b + frac 6 j)) : Le a b := by
  cases Int.decLe (a.num * b.den) (b.num * a.den) with
  | isTrue hle => exact hle
  | isFalse hgt =>
    exfalso
    have hD : 1 ≤ a.num * b.den - b.num * a.den := by omega
    have hj : a.num * ((b.den * (6 * a.den * b.den + 1) : Nat) : Int) ≤
        (b.num * ((6 * a.den * b.den + 1 : Nat) : Int) + 6 * (b.den : Int)) * (a.den : Int) :=
      h (6 * a.den * b.den)
    have hJ : ((6 * a.den * b.den + 1 : Nat) : Int) = 6 * (a.den : Int) * b.den + 1 := by
      push_cast; iring
    rw [Int.natCast_mul, hJ] at hj
    have hA : (0 : Int) ≤ a.den := Int.natCast_nonneg _
    have hB : (0 : Int) ≤ b.den := Int.natCast_nonneg _
    generalize (a.den : Int) = A at hj hD hA
    generalize (b.den : Int) = B at hj hD hB
    have h0 : 0 ≤ 6 * A * B := Int.mul_nonneg (Int.mul_nonneg (by decide) hA) hB
    -- `D · (6AB + 1) ≤ 6AB` with `D = a.num·B − b.num·A ≥ 1`: impossible
    have hmain : (a.num * B - b.num * A) * (6 * A * B + 1) ≤ 6 * A * B := by
      have e1 : a.num * (B * (6 * A * B + 1)) = a.num * B * (6 * A * B + 1) := by iring
      have e2 : (b.num * (6 * A * B + 1) + 6 * B) * A = b.num * A * (6 * A * B + 1) + 6 * A * B :=
          by
        iring
      have e3 : (a.num * B - b.num * A) * (6 * A * B + 1) =
          a.num * B * (6 * A * B + 1) - b.num * A * (6 * A * B + 1) := by iring
      rw [e1, e2] at hj; rw [e3]; omega
    have hmul : 6 * A * B + 1 ≤ (a.num * B - b.num * A) * (6 * A * B + 1) := by
      have := Int.mul_le_mul_of_nonneg_right hD (show (0 : Int) ≤ 6 * A * B + 1 by omega)
      rwa [Int.one_mul] at this
    omega

/-- `a − e = ((a − b) + (b − c)) + ((c − d) + (d − e))`. -/
theorem telescope (a b c d e : Q) :
    Eqv (a - e) (((a - b) + (b - c)) + ((c - d) + (d - e))) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- The bookkeeping in Bishop's transitivity argument: `2/(n+1) + 6/(j+1)`. -/
theorem six_bound (n j : Nat) :
    Eqv (((invSucc n + invSucc j) + (invSucc j + invSucc j)) +
      ((invSucc j + invSucc j) + (invSucc j + invSucc n))) (invSucc n + invSucc n + frac 6 j) := by
  unfold Eqv; simp only [add_num, add_den]
  simp only [invSucc, frac, Int.natCast_mul]
  push_cast; iring

/-! ## Lemmas for multiplication of reals -/

theorem abs_mul (a b : Q) : Eqv (abs (a * b)) (abs a * abs b) := by
  unfold Eqv
  change ((a.num * b.num).natAbs : Int) * ((a.den * b.den : Nat) : Int) =
    ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.natAbs_mul, Int.natCast_mul]

/-- `ab − cd = a(b − d) + d(a − c)`. -/
theorem mul_sub_mul (a b c d : Q) : Eqv (a * b - c * d) (a * (b - d) + d * (a - c)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

theorem num_nonneg_of_le {a : Q} (h : Le 0 a) : 0 ≤ a.num := by
  have h1 : (0 : Int) * a.den ≤ a.num * 1 := h
  rw [Int.zero_mul, Int.mul_one] at h1; exact h1

/-- `0 ≤ a ≤ b`, `0 ≤ c ≤ d` give `ac ≤ bd`. -/
theorem mul_le_mul {a b c d : Q} (ha : Le 0 a) (hab : Le a b) (hc : Le 0 c) (hcd : Le c d) :
    Le (a * c) (b * d) := by
  unfold Le at *
  simp only [mul_num, mul_den, Int.natCast_mul]
  have ha' := num_nonneg_of_le ha; have hc' := num_nonneg_of_le hc
  have hb' : 0 ≤ b.num := by
    have := Int.mul_nonneg ha' (Int.natCast_nonneg b.den)
    have h2 := Int.le_trans this hab
    exact Int.nonneg_of_mul_nonneg_left h2 a.den_pos_int
  have hdb := b.den_pos_int; have hdd := d.den_pos_int; have hda := a.den_pos_int
  have hdc := c.den_pos_int
  calc a.num * c.num * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by iring
    _ ≤ (b.num * a.den) * (c.num * d.den) :=
        Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc' (Int.le_of_lt hdd))
    _ ≤ (b.num * a.den) * (d.num * c.den) :=
        Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb' (Int.le_of_lt hda))
    _ = b.num * d.num * (a.den * c.den) := by iring

theorem le_add_of_nonneg_right {a b : Q} (hb : Le 0 b) : Le a (a + b) := by
  unfold Le
  simp only [add_num, add_den, Int.natCast_mul]
  have hb' := num_nonneg_of_le hb
  have hda := a.den_pos_int
  calc a.num * (a.den * b.den) = a.num * b.den * a.den := by iring
    _ ≤ a.num * b.den * a.den + b.num * a.den * a.den :=
        Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.mul_nonneg hb' (Int.le_of_lt hda))
          (Int.le_of_lt hda))
    _ = (a.num * b.den + b.num * a.den) * a.den := by iring

/-- `|a| ≤ ⌊|a|⌋ + 1`. -/
theorem abs_le_floor_succ (a : Q) : Le (abs a) (ofInt ((a.num.natAbs / a.den + 1 : Nat) : Int)) :=
    by
  unfold Le
  change (a.num.natAbs : Int) * 1 ≤ ((a.num.natAbs / a.den + 1 : Nat) : Int) * a.den
  have h := Nat.lt_mul_div_succ a.num.natAbs a.den_pos
  rw [Int.mul_one, ← Int.natCast_mul, Nat.mul_comm]
  exact Int.ofNat_le.2 (Nat.le_of_lt h)

theorem invSucc_le_one (n : Nat) : Le (invSucc n) 1 := by
  unfold Le; change (1 : Int) * 1 ≤ 1 * ((n + 1 : Nat) : Int); push_cast; omega

theorem ofInt_add (p q : Int) : Eqv (ofInt p + ofInt q) (ofInt (p + q)) := by
  unfold Eqv; change (p * 1 + q * 1) * 1 = (p + q) * (1 * 1 : Nat); push_cast; iring

theorem ofInt_le {p q : Int} (h : p ≤ q) : Le (ofInt p) (ofInt q) := by
  unfold Le; change p * 1 ≤ q * 1; rw [Int.mul_one, Int.mul_one]; exact h

/-- `a = b + (a − b)`. -/
theorem eq_add_sub (a b : Q) : Eqv a (b + (a - b)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- The bookkeeping for multiplication of reals: at index `2B(m+1) − 1` the error `1/(2B(m+1))`
  times the bound `B`, twice, is `1/(m+1)`. -/
theorem mul_bound_arith (B m n : Nat) (hB : 1 ≤ B) :
    Eqv (ofInt B * (invSucc (2 * B * m + 2 * B - 1) + invSucc (2 * B * n + 2 * B - 1)) +
        ofInt B * (invSucc (2 * B * m + 2 * B - 1) + invSucc (2 * B * n + 2 * B - 1)))
      (invSucc m + invSucc n) := by
  have em : 2 * B * m + 2 * B - 1 + 1 = 2 * B * (m + 1) := by rw [Nat.mul_succ]; omega
  have en : 2 * B * n + 2 * B - 1 + 1 = 2 * B * (n + 1) := by rw [Nat.mul_succ]; omega
  unfold Eqv
  simp only [add_num, add_den, mul_num, mul_den]
  change ((B : Int) * (1 * (((2 * B * n + 2 * B - 1 + 1) : Nat) : Int) +
        1 * (((2 * B * m + 2 * B - 1 + 1) : Nat) : Int)) *
        ((1 * ((2 * B * m + 2 * B - 1 + 1) * (2 * B * n + 2 * B - 1 + 1)) : Nat) : Int) +
      (B : Int) * (1 * (((2 * B * n + 2 * B - 1 + 1) : Nat) : Int) +
        1 * (((2 * B * m + 2 * B - 1 + 1) : Nat) : Int)) *
        ((1 * ((2 * B * m + 2 * B - 1 + 1) * (2 * B * n + 2 * B - 1 + 1)) : Nat) : Int)) *
      (((m + 1) * (n + 1) : Nat) : Int) =
    (1 * ((n + 1 : Nat) : Int) + 1 * ((m + 1 : Nat) : Int)) *
      (((1 * ((2 * B * m + 2 * B - 1 + 1) * (2 * B * n + 2 * B - 1 + 1))) *
        (1 * ((2 * B * m + 2 * B - 1 + 1) * (2 * B * n + 2 * B - 1 + 1))) : Nat) : Int)
  rw [em, en]
  push_cast; iring

/-- `1/(n+1)` is antitone in `n`. -/
theorem invSucc_anti {i j : Nat} (h : i ≤ j) : Le (invSucc j) (invSucc i) := by
  unfold Le; change (1 : Int) * ((i + 1 : Nat) : Int) ≤ 1 * ((j + 1 : Nat) : Int)
  rw [Int.one_mul, Int.one_mul]; exact Int.ofNat_le.2 (Nat.succ_le_succ h)

/-- `a − c = (a − b) + (b − c)`. -/
theorem sub_split (a b c : Q) : Eqv (a - c) ((a - b) + (b - c)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- `a − d = (a − b) + ((b − c) + (c − d))`. -/
theorem sub_split3 (a b c d : Q) : Eqv (a - d) ((a - b) + ((b - c) + (c - d))) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem le_add_of_nonneg_left {a b : Q} (ha : Le 0 a) : Le b (a + b) :=
  le_of_le_of_eqv (le_add_of_nonneg_right ha) (add_comm b a)

theorem frac_le_frac {k l : Int} (h : k ≤ l) (r : Nat) : Le (frac k r) (frac l r) := by
  unfold Le; change k * ((r + 1 : Nat) : Int) ≤ l * ((r + 1 : Nat) : Int)
  exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)

/-- The three error terms of a limit at a common index `r` sum to exactly
  `1/(m+1) + 1/(n+1) + 4/(r+1)`. -/
theorem lim_bound_eqv (m n r : Nat) :
    Eqv ((invSucc (2 * m + 1) + invSucc r) +
        ((invSucc (2 * m + 1) + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc m + invSucc n) + frac 4 r) := by
  unfold Eqv; simp only [add_num, add_den]
  simp only [invSucc, frac, Int.natCast_mul]
  push_cast; iring

theorem lim_bound (m n r : Nat) :
    Le ((invSucc (2 * m + 1) + invSucc r) +
        ((invSucc (2 * m + 1) + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc m + invSucc n) + frac 6 r) :=
  le_of_eqv_of_le (eqv_symm (lim_bound_eqv m n r))
    (add_le_add (le_refl _) (frac_le_frac (by decide) r))

/-- The bookkeeping for `lim_spec`: exactly `1/(k+1) + 2/(n+1) + 4/(r+1)`. -/
theorem lim_spec_bound_eqv (k n r : Nat) :
    Eqv ((invSucc n + invSucc r) +
        ((invSucc k + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc k + (invSucc n + invSucc n)) + frac 4 r) := by
  unfold Eqv; simp only [add_num, add_den]
  simp only [invSucc, frac, Int.natCast_mul]
  push_cast; iring

theorem lim_spec_bound (k n r : Nat) :
    Le ((invSucc n + invSucc r) +
        ((invSucc k + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc k + (invSucc n + invSucc n)) + frac 6 r) :=
  le_of_eqv_of_le (eqv_symm (lim_spec_bound_eqv k n r))
    (add_le_add (le_refl _) (frac_le_frac (by decide) r))

/-- Two one-sided bounds give a bound on `|a − b|`. -/
theorem abs_sub_le_of {a b c : Q} (h₁ : Le a (b + c)) (h₂ : Le b (a + c)) : Le (abs (a - b)) c := by
  unfold Le at *
  simp only [add_num, add_den, Int.natCast_mul] at h₁ h₂
  change ((a.num * b.den + -b.num * a.den).natAbs : Int) * c.den ≤ c.num * ((a.den * b.den : Nat)
      : Int)
  rw [Int.natCast_mul]
  have hc := c.den_pos_int; have ha := a.den_pos_int; have hb := b.den_pos_int
  -- `X · c.den ≤ Y` and `−X · c.den ≤ Y`, with `X = a.num·b.den − b.num·a.den`
  have u₁ : (a.num * b.den + -b.num * a.den) * c.den ≤ c.num * (a.den * b.den) := by
    apply Int.le_of_mul_le_mul_right _ ha
    have e1 : (a.num * b.den + -b.num * a.den) * c.den * a.den =
        a.num * (b.den * c.den) * a.den - b.num * c.den * a.den * a.den := by iring
    have e2 : c.num * (a.den * b.den) * a.den = c.num * b.den * a.den * a.den := by iring
    have e3 : (b.num * c.den + c.num * b.den) * a.den * a.den =
        b.num * c.den * a.den * a.den + c.num * b.den * a.den * a.den := by iring
    have := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt ha)
    rw [e3] at this; rw [e1, e2]; omega
  have u₂ : -(a.num * b.den + -b.num * a.den) * c.den ≤ c.num * (a.den * b.den) := by
    apply Int.le_of_mul_le_mul_right _ hb
    have e1 : -(a.num * b.den + -b.num * a.den) * c.den * b.den =
        b.num * (a.den * c.den) * b.den - a.num * c.den * b.den * b.den := by iring
    have e2 : c.num * (a.den * b.den) * b.den = c.num * a.den * b.den * b.den := by iring
    have e3 : (a.num * c.den + c.num * a.den) * b.den * b.den =
        a.num * c.den * b.den * b.den + c.num * a.den * b.den * b.den := by iring
    have := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt hb)
    rw [e3] at this; rw [e1, e2]; omega
  generalize a.num * b.den + -b.num * a.den = X at u₁ u₂ ⊢
  cases Int.natAbs_eq X with
  | inl h => rw [h] at u₁; exact u₁
  | inr h =>
    have : -X = (X.natAbs : Int) := by omega
    rw [this] at u₂; exact u₂

theorem le_add_of_le {a b c : Q} (h : Le a b) (hc : Le 0 c) : Le a (b + c) :=
  le_trans h (le_add_of_nonneg_right hc)

/-! ## Reciprocals -/

/-- `1/a` for `a` with positive numerator. -/
def inv (a : Q) (h : 0 < a.num) : Q := ⟨a.den, a.num.toNat, by omega⟩

theorem num_pos_of_ge {a : Q} {c : Nat} (h : Le (invSucc c) a) : 0 < a.num := by
  have h1 : (1 : Int) * a.den ≤ a.num * ((c + 1 : Nat) : Int) := h
  have hd := a.den_pos_int
  cases Int.decLt 0 a.num with
  | isTrue h' => exact h'
  | isFalse h' =>
    exfalso
    have hc : (0 : Int) ≤ ((c + 1 : Nat) : Int) := Int.natCast_nonneg _
    have : a.num * ((c + 1 : Nat) : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hc
    omega

/-- `a ≥ 1/(c+1)` in integer form: `a.den ≤ (c+1)·a.num`. -/
theorem den_le_of_ge {a : Q} {c : Nat} (h : Le (invSucc c) a) :
    (a.den : Int) ≤ ((c + 1 : Nat) : Int) * a.num := by
  have h1 : (1 : Int) * a.den ≤ a.num * ((c + 1 : Nat) : Int) := h
  rw [Int.one_mul, Int.mul_comm] at h1; exact h1

/-- **`|1/a − 1/b| ≤ (c+1)² · |a − b|`** when `a, b ≥ 1/(c+1)`. -/
theorem inv_sub_le {a b : Q} {c : Nat} (ha : Le (invSucc c) a) (hb : Le (invSucc c) b) :
    Le (abs (inv a (num_pos_of_ge ha) - inv b (num_pos_of_ge hb)))
      (ofInt (((c + 1) * (c + 1) : Nat) : Int) * abs (a - b)) := by
  have pa := num_pos_of_ge ha; have pb := num_pos_of_ge hb
  have da := den_le_of_ge ha; have db := den_le_of_ge hb
  unfold Le
  change ((((a.den : Int) * ((b.num.toNat : Nat) : Int) + -(b.den : Int) * ((a.num.toNat : Nat) :
      Int)).natAbs : Int)) *
      (((1 * (a.den * b.den)) : Nat) : Int) ≤
    ((((c + 1) * (c + 1) : Nat) : Int) * ((a.num * b.den + -b.num * a.den).natAbs : Int)) *
      (((a.num.toNat * b.num.toNat : Nat) : Int))
  have ta : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (by omega)
  have tb : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (by omega)
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, ta, tb]
  -- the two numerators are negatives of each other
  have e : (a.den : Int) * b.num + -(b.den : Int) * a.num = -(a.num * b.den + -b.num * a.den) := by
    iring
  rw [e, Int.natAbs_neg]
  generalize hX : ((a.num * b.den + -b.num * a.den).natAbs : Int) = X
  have hX0 : 0 ≤ X := by rw [← hX]; exact Int.natCast_nonneg _
  -- `a.den · b.den ≤ (c+1)² · a.num · b.num`
  have hab : (a.den : Int) * b.den ≤ ((c + 1 : Nat) : Int) * ((c + 1 : Nat) : Int) * (a.num *
      b.num) := by
    have h1 := Int.mul_le_mul da db (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _)
        (by omega))
    have e2 : ((c + 1 : Nat) : Int) * a.num * (((c + 1 : Nat) : Int) * b.num) =
        ((c + 1 : Nat) : Int) * ((c + 1 : Nat) : Int) * (a.num * b.num) := by iring
    rw [e2] at h1; exact h1
  calc X * ((a.den : Int) * b.den) ≤
        X * (((c + 1 : Nat) : Int) * ((c + 1 : Nat) : Int) * (a.num * b.num)) :=
        Int.mul_le_mul_of_nonneg_left hab hX0
    _ = ((c + 1 : Nat) : Int) * ((c + 1 : Nat) : Int) * X * (a.num * b.num) := by iring

/-- `S · 1/(p+1) ≤ 1/(m+1)` when `S (m+1) ≤ p + 1`. -/
theorem ofInt_mul_invSucc_le {S p m : Nat} (h : S * (m + 1) ≤ p + 1) :
    Le (ofInt (S : Int) * invSucc p) (invSucc m) := by
  unfold Le
  change (S : Int) * 1 * ((m + 1 : Nat) : Int) ≤ 1 * ((1 * (p + 1) : Nat) : Int)
  rw [Int.mul_one, Int.one_mul, Nat.one_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.2 h

theorem ofInt_nonneg (S : Nat) : Le 0 (ofInt (S : Int)) := by
  unfold Le; change (0 : Int) * 1 ≤ (S : Int) * 1
  rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg _

/-- The bookkeeping of Bishop's criterion: `(1/(n+1) + 1/(j+1)) + (1/(j+1) + (1/(j+1) + 1/(n+1)))`
  is exactly `2/(n+1) + 3/(j+1)`. -/
theorem crit_bound_eqv (n j : Nat) :
    Eqv ((invSucc n + invSucc j) + (invSucc j + (invSucc j + invSucc n)))
      ((invSucc n + invSucc n) + frac 3 j) := by
  unfold Eqv; simp only [add_num, add_den]
  simp only [invSucc, frac, Int.natCast_mul]
  push_cast; iring

/-- `a · (1/b) − 1 = (a − b) · (1/b)`. -/
theorem mul_inv_sub_one (a b : Q) (h : 0 < b.num) : Eqv (a * inv b h - 1) ((a - b) * inv b h) := by
  have t : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (by omega)
  unfold Eqv
  change (a.num * (b.den : Int) * ((1 : Nat) : Int) + -1 * ((a.den * b.num.toNat : Nat) : Int)) *
      (((a.den * b.den) * b.num.toNat : Nat) : Int) =
    ((a.num * b.den + -b.num * a.den) * b.den) * (((a.den * b.num.toNat) * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one, t]
  iring

/-- `|1/b| ≤ c + 1` when `b ≥ 1/(c+1)`. -/
theorem abs_inv_le {b : Q} {c : Nat} (hb : Le (invSucc c) b) :
    Le (abs (inv b (num_pos_of_ge hb))) (ofInt ((c + 1 : Nat) : Int)) := by
  have d := den_le_of_ge hb
  have p := num_pos_of_ge hb
  unfold Le
  change (((b.den : Int)).natAbs : Int) * 1 ≤ ((c + 1 : Nat) : Int) * ((b.num.toNat : Nat) : Int)
  rw [Int.natAbs_natCast, Int.mul_one, Int.toNat_of_nonneg (by omega)]
  exact d

/-- `(1/(a+1) + 1/(q+1)) · (c+1) ≤ 1/(j+1)` when `a ≤ q` and `2(c+1)(j+1) ≤ a + 1`. -/
theorem two_err_le {a q c j : Nat} (haq : a ≤ q) (h : 2 * (c + 1) * (j + 1) ≤ a + 1) :
    Le ((invSucc a + invSucc q) * ofInt ((c + 1 : Nat) : Int)) (invSucc j) := by
  have s1 : Le ((invSucc a + invSucc q) * ofInt ((c + 1 : Nat) : Int))
      ((invSucc a + invSucc a) * ofInt ((c + 1 : Nat) : Int)) :=
    mul_le_mul (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (add_le_add (le_refl _) (invSucc_anti haq)) (ofInt_nonneg _) (le_refl _)
  refine le_trans s1 ?_
  unfold Le; simp only [add_num, add_den, mul_num, mul_den]
  change (1 * ((a + 1 : Nat) : Int) + 1 * ((a + 1 : Nat) : Int)) * ((c + 1 : Nat) : Int) *
      ((j + 1 : Nat) : Int) ≤ 1 * ((((a + 1) * (a + 1)) * 1 : Nat) : Int)
  have h' := Int.ofNat_le.2 h
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at h' ⊢
  generalize hA : (a : Int) + 1 = A at h' ⊢
  have hA0 : 0 ≤ A := by omega
  calc (1 * A + 1 * A) * ((c : Int) + 1) * ((j : Int) + 1) = A * (2 * ((c : Int) + 1) * ((j : Int)
      + 1)) := by
        iring
    _ ≤ A * A := Int.mul_le_mul_of_nonneg_left h' hA0
    _ = 1 * (A * A * 1) := by iring

/-- `|a − b| ≤ e` gives `a ≤ b + e`. -/
theorem le_add_of_abs_sub_le {a b e : Q} (h : Le (abs (a - b)) e) : Le a (b + e) := by
  unfold Le at *
  simp only [add_num, add_den, Int.natCast_mul] at *
  have h' : ((a.num * b.den + -b.num * a.den).natAbs : Int) * e.den ≤
      e.num * ((a.den * b.den : Nat) : Int) := h
  rw [Int.natCast_mul] at h'
  have hX : a.num * b.den + -b.num * a.den ≤ ((a.num * b.den + -b.num * a.den).natAbs : Int) :=
    Int.le_natAbs
  have he := e.den_pos_int; have hb := b.den_pos_int; have ha := a.den_pos_int
  have s1 := Int.mul_le_mul_of_nonneg_right hX (Int.le_of_lt he)
  have s2 := Int.le_trans s1 h'
  -- `(a.num·b.den − b.num·a.den)·e.den ≤ e.num·a.den·b.den`, multiply by `b.den`
  have s3 := Int.mul_le_mul_of_nonneg_right s2 (Int.le_of_lt hb)
  have e1 : (a.num * b.den + -b.num * a.den) * e.den * b.den =
      a.num * (b.den * e.den) * b.den - b.num * e.den * a.den * b.den := by iring
  have e2 : e.num * (a.den * b.den) * b.den = e.num * b.den * a.den * b.den := by iring
  have e3 : (b.num * e.den + e.num * b.den) * a.den * b.den =
      b.num * e.den * a.den * b.den + e.num * b.den * a.den * b.den := by iring
  rw [e1, e2] at s3
  apply Int.le_of_mul_le_mul_right _ hb
  rw [e3]; omega

/-- Cancellation: `u + w ≤ b + w` gives `u ≤ b`. -/
theorem le_of_add_le_add_right {u b w : Q} (h : Le (u + w) (b + w)) : Le u b := by
  unfold Le at *
  simp only [add_num, add_den, Int.natCast_mul] at h
  have hw := w.den_pos_int
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos hw hw)
  have e1 : (u.num * w.den + w.num * u.den) * (b.den * w.den) =
      u.num * b.den * (w.den * w.den) + w.num * u.den * b.den * w.den := by iring
  have e2 : (b.num * w.den + w.num * b.den) * (u.den * w.den) =
      b.num * u.den * (w.den * w.den) + w.num * u.den * b.den * w.den := by iring
  rw [e1, e2] at h; omega

/-! ## Strict order -/

theorem lt_irrefl (a : Q) : ¬ Lt a a := Int.lt_irrefl _

theorem le_of_lt {a b : Q} (h : Lt a b) : Le a b := Int.le_of_lt h

theorem lt_of_le_of_lt {a b c : Q} (h₁ : Le a b) (h₂ : Lt b c) : Lt a c := by
  unfold Le Lt at *
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt b.den_pos_int)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt c.den_pos_int)
    _ = (b.num * c.den) * a.den := by iring
    _ < (c.num * b.den) * a.den := Int.mul_lt_mul_of_pos_right h₂ a.den_pos_int
    _ = c.num * a.den * b.den := by iring

theorem lt_of_lt_of_le {a b c : Q} (h₁ : Lt a b) (h₂ : Le b c) : Lt a c := by
  unfold Le Lt at *
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt b.den_pos_int)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ < (b.num * a.den) * c.den := Int.mul_lt_mul_of_pos_right h₁ c.den_pos_int
    _ = (b.num * c.den) * a.den := by iring
    _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt a.den_pos_int)
    _ = c.num * a.den * b.den := by iring

theorem not_lt_of_le {a b : Q} (h : Le a b) : ¬ Lt b a := fun h' => by
  unfold Le Lt at *; omega

/-- Strict addition: `a < b` and `c ≤ d` give `a + c < b + d`. -/
theorem add_lt_add_of_lt_of_le {a b c d : Q} (h₁ : Lt a b) (h₂ : Le c d) : Lt (a + c) (b + d) := by
  unfold Le Lt at *
  simp only [add_num, add_den, Int.natCast_mul]
  have hb := b.den_pos_int; have hd := d.den_pos_int; have ha := a.den_pos_int
  have hc := c.den_pos_int
  have e₁ := Int.mul_lt_mul_of_pos_right h₁ (Int.mul_pos hc hd)
  have e₂ := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt (Int.mul_pos ha hb))
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by iring
    _ < b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) :=
        Int.add_lt_add_of_lt_of_le e₁ e₂
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by iring

/-- `2/(n+1) > 1/(n+1)`, as `1/(n+1) < 0 + 2/(n+1)` style facts follow from this. -/
theorem invSucc_lt_double (n : Nat) : Lt (invSucc n) (invSucc n + invSucc n) := by
  unfold Lt; simp only [add_num, add_den]
  change (1 : Int) * (((n + 1) * (n + 1) : Nat) : Int) <
    (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((n + 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  generalize hN : (n : Int) + 1 = N
  have : 0 < N := by omega
  have h2 : N * N < (N + N) * N := by
    have := Int.mul_lt_mul_of_pos_right (show N < N + N by omega) this; exact this
  calc 1 * (N * N) = N * N := Int.one_mul _
    _ < (N + N) * N := h2
    _ = (1 * N + 1 * N) * N := by iring

/-! ## Lemmas for cotransitivity -/

theorem lt_of_not_le {a b : Q} (h : ¬ Le a b) : Lt b a := by
  unfold Le Lt at *; omega

/-- Strict cancellation: `u + w < b + w` gives `u < b`. -/
theorem lt_of_add_lt_add_right {u b w : Q} (h : Lt (u + w) (b + w)) : Lt u b := by
  unfold Lt at *
  simp only [add_num, add_den, Int.natCast_mul] at h
  have hw := w.den_pos_int
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt (Int.mul_pos hw hw))
  have e1 : (u.num * w.den + w.num * u.den) * (b.den * w.den) =
      u.num * b.den * (w.den * w.den) + w.num * u.den * b.den * w.den := by iring
  have e2 : (b.num * w.den + w.num * b.den) * (u.den * w.den) =
      b.num * u.den * (w.den * w.den) + w.num * u.den * b.den * w.den := by iring
  rw [e1, e2] at h; omega

/-- Halving: `a + a < b + b` gives `a < b`. -/
theorem lt_of_double_lt {a b : Q} (h : Lt (a + a) (b + b)) : Lt a b := by
  unfold Lt at *
  simp only [add_num, add_den, Int.natCast_mul] at h
  have ha := a.den_pos_int; have hb := b.den_pos_int
  apply Int.lt_of_mul_lt_mul_right _
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos ha hb) (by decide : (0:Int) < 2)))
  have e1 : (a.num * a.den + a.num * a.den) * (b.den * b.den) =
      a.num * b.den * (a.den * b.den * 2) := by iring
  have e2 : (b.num * b.den + b.num * b.den) * (a.den * a.den) =
      b.num * a.den * (a.den * b.den * 2) := by iring
  rw [e1, e2] at h; exact h

/-- The gap: if `W < Y` then `W + 6/(m+1) < Y` for `m = 6 · W.den · Y.den`. -/
theorem gap_frac {W Y : Q} (h : Lt W Y) : Lt (W + frac 6 (6 * W.den * Y.den)) Y := by
  unfold Lt at *
  simp only [add_num, add_den]
  change (W.num * ((6 * W.den * Y.den + 1 : Nat) : Int) + 6 * (W.den : Int)) * (Y.den : Int) <
    Y.num * ((W.den * (6 * W.den * Y.den + 1) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
  generalize hA : (W.den : Int) = A at h ⊢
  generalize hB : (Y.den : Int) = B at h ⊢
  have hA0 : 0 ≤ A := by rw [← hA]; exact Int.natCast_nonneg _
  have hB0 : 0 ≤ B := by rw [← hB]; exact Int.natCast_nonneg _
  -- `D = Y.num·A − W.num·B ≥ 1` and `6AB < D (6AB + 1)`
  have hD : 1 ≤ Y.num * A - W.num * B := by omega
  have hAB : 0 ≤ 6 * A * B := Int.mul_nonneg (Int.mul_nonneg (by decide) hA0) hB0
  have hmul := Int.mul_le_mul_of_nonneg_right hD (show (0 : Int) ≤ 6 * A * B + 1 by omega)
  rw [Int.one_mul] at hmul
  have e1 : (W.num * (6 * A * B + 1) + 6 * A) * B =
      W.num * B * (6 * A * B + 1) + 6 * A * B := by iring
  have e2 : Y.num * (A * (6 * A * B + 1)) = Y.num * A * (6 * A * B + 1) := by iring
  have e3 : (Y.num * A - W.num * B) * (6 * A * B + 1) =
      Y.num * A * (6 * A * B + 1) - W.num * B * (6 * A * B + 1) := by iring
  rw [e1, e2]; rw [e3] at hmul; omega

end Q

end TDLean.Constructive
