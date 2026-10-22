/-
  TDLean.PureReal.Int -- **R1: the integers with no axioms at all**, as pairs `(p, n)` of naturals
  read `p − n` (every core `Int` lemma uses `propext`, even `Int.add_comm`).

  * `Z`, `Z.Eqv` (`a.p + b.n = b.p + a.n`), an equivalence, decidable;
  * `+`, `−`, `×`, `0`, `1`, numerals; each respects `Eqv`;
  * the order `Le`/`Lt` (decidable), reflexive, transitive, antisymmetric up to `Eqv`, total;
    `≤` respects `Eqv` and addition; nonnegatives are closed under `×`;
  * `Z.ofNat` embeds `ℕ`, preserving `+`, `×`, `≤`;
  * `natAbs`: `|a|` read off from either side, `|−a| = |a|`, respecting equality;
  * proofs by `nring` (axiom-free normal forms); the ring laws are in `ZRing` (by `zring`).

  Guards: `TDLean/Audit/PureRealWave1.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.NatRing
import TDLean.Factor.PureRat

namespace TDLean.PureReal

open TDLean.Factor.Pure (add_left_cancel' add_sub_of_le' sub_eq_zero_of_le')

/-- **An integer** `p − n`, as a pair of naturals. -/
structure Z where
  p : Nat
  n : Nat

namespace Z

/-- **Equality of integers.** -/
def Eqv (a b : Z) : Prop := a.p + b.n = b.p + a.n

def Le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def Lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

instance decEqv (a b : Z) : Decidable (Eqv a b) := Nat.decEq _ _
instance decLe (a b : Z) : Decidable (Le a b) := Nat.decLe _ _
instance decLt (a b : Z) : Decidable (Lt a b) := Nat.decLt _ _

def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + b.p * a.n⟩
def ofNat (k : Nat) : Z := ⟨k, 0⟩

instance : Add Z := ⟨add⟩
instance : Neg Z := ⟨neg⟩
instance : Sub Z := ⟨sub⟩
instance : Mul Z := ⟨mul⟩
instance (k : Nat) : OfNat Z k := ⟨ofNat k⟩

theorem add_p (a b : Z) : (a + b).p = a.p + b.p := rfl
theorem add_n (a b : Z) : (a + b).n = a.n + b.n := rfl
theorem neg_p (a : Z) : (-a).p = a.n := rfl
theorem neg_n (a : Z) : (-a).n = a.p := rfl
theorem mul_p (a b : Z) : (a * b).p = a.p * b.p + a.n * b.n := rfl
theorem mul_n (a b : Z) : (a * b).n = a.p * b.n + b.p * a.n := rfl

theorem add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by rw [h1, h2]

/-! ### Equality is an equivalence -/

theorem eqv_refl (a : Z) : Eqv a a := rfl

theorem eqv_symm {a b : Z} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Z} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  have s : a.p + c.n + (b.p + b.n) = c.p + a.n + (b.p + b.n) :=
    calc a.p + c.n + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by nring
      _ = (b.p + a.n) + (c.p + b.n) := add_congr h1 h2
      _ = c.p + a.n + (b.p + b.n) := by nring
  rw [Nat.add_comm _ (b.p + b.n), Nat.add_comm _ (b.p + b.n)] at s
  exact add_left_cancel' s

/-! ### Operations respect equality -/

theorem add_respects {a a' b b' : Z} (h1 : Eqv a a') (h2 : Eqv b b') : Eqv (a + b) (a' + b') := by
  show a.p + b.p + (a'.n + b'.n) = a'.p + b'.p + (a.n + b.n)
  calc a.p + b.p + (a'.n + b'.n) = (a.p + a'.n) + (b.p + b'.n) := by nring
    _ = (a'.p + a.n) + (b'.p + b.n) := add_congr h1 h2
    _ = a'.p + b'.p + (a.n + b.n) := by nring

theorem neg_respects {a a' : Z} (h : Eqv a a') : Eqv (-a) (-a') := by
  show a.n + a'.p = a'.n + a.p
  rw [Nat.add_comm, ← h, Nat.add_comm]

theorem sub_respects {a a' b b' : Z} (h1 : Eqv a a') (h2 : Eqv b b') : Eqv (a - b) (a' - b') :=
  add_respects h1 (neg_respects h2)

theorem mul_respects_left {a a' : Z} (h : Eqv a a') (b : Z) : Eqv (a * b) (a' * b) := by
  show a.p * b.p + a.n * b.n + (a'.p * b.n + b.p * a'.n) = a'.p * b.p + a'.n * b.n + (a.p * b.n + b.p * a.n)
  calc a.p * b.p + a.n * b.n + (a'.p * b.n + b.p * a'.n)
      = (a.p + a'.n) * b.p + (a'.p + a.n) * b.n := by nring
    _ = (a'.p + a.n) * b.p + (a.p + a'.n) * b.n :=
        add_congr (congrArg (· * b.p) h) (congrArg (· * b.n) h.symm)
    _ = a'.p * b.p + a'.n * b.n + (a.p * b.n + b.p * a.n) := by nring

theorem mul_comm_eqv (a b : Z) : Eqv (a * b) (b * a) := by
  show a.p * b.p + a.n * b.n + (b.p * a.n + a.p * b.n) = b.p * a.p + b.n * a.n + (a.p * b.n + b.p * a.n)
  nring

theorem mul_respects {a a' b b' : Z} (h1 : Eqv a a') (h2 : Eqv b b') : Eqv (a * b) (a' * b') :=
  eqv_trans (mul_respects_left h1 b) (eqv_trans (mul_comm_eqv a' b)
    (eqv_trans (mul_respects_left h2 a') (mul_comm_eqv b' a')))

/-! ### Order -/

theorem le_refl (a : Z) : Le a a := Nat.le_refl _

theorem le_of_eqv {a b : Z} (h : Eqv a b) : Le a b := Nat.le_of_eq h

/-- **`≤` from a witness**: `b = a + c` with `c ≥ 0`. -/
theorem le_of_witness {a b : Z} (c : Nat) (h : b.p + a.n = a.p + b.n + c) : Le a b := by
  show a.p + b.n ≤ b.p + a.n
  rw [h]
  exact Nat.le_add_right _ _

/-- …and the witness, from `≤`. -/
theorem witness_of_le {a b : Z} (h : Le a b) : b.p + a.n = a.p + b.n + (b.p + a.n - (a.p + b.n)) :=
  (add_sub_of_le' h).symm

theorem le_trans {a b c : Z} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  have w1 := witness_of_le h1
  have w2 := witness_of_le h2
  generalize b.p + a.n - (a.p + b.n) = x at w1
  generalize c.p + b.n - (b.p + c.n) = y at w2
  have s : c.p + a.n + (b.p + b.n) = a.p + c.n + (x + y) + (b.p + b.n) :=
    calc c.p + a.n + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by nring
      _ = (a.p + b.n + x) + (b.p + c.n + y) := add_congr w1 w2
      _ = a.p + c.n + (x + y) + (b.p + b.n) := by nring
  rw [Nat.add_comm _ (b.p + b.n), Nat.add_comm _ (b.p + b.n)] at s
  exact le_of_witness (x + y) (add_left_cancel' s)

theorem le_antisymm {a b : Z} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  show a.p + b.n = b.p + a.n
  exact Nat.le_antisymm h1 h2

theorem le_total (a b : Z) : Le a b ∨ Le b a := by
  cases Nat.lt_or_ge (a.p + b.n) (b.p + a.n) with
  | inl h => exact .inl (Nat.le_of_lt h)
  | inr h => exact .inr h

theorem le_respects {a a' b b' : Z} (ha : Eqv a a') (hb : Eqv b b') (h : Le a b) : Le a' b' := by
  have w := witness_of_le h
  generalize b.p + a.n - (a.p + b.n) = c at w
  refine le_of_witness c ?_
  have s : b'.p + a'.n + (a.p + b.n) = a'.p + b'.n + c + (a.p + b.n) :=
    calc b'.p + a'.n + (a.p + b.n) = (a.p + a'.n) + (b'.p + b.n) := by nring
      _ = (a'.p + a.n) + (b.p + b'.n) := add_congr ha hb.symm
      _ = a'.p + b'.n + (b.p + a.n) := by nring
      _ = a'.p + b'.n + (a.p + b.n + c) := by rw [w]
      _ = a'.p + b'.n + c + (a.p + b.n) := by nring
  rw [Nat.add_comm _ (a.p + b.n), Nat.add_comm _ (a.p + b.n)] at s
  exact add_left_cancel' s

theorem add_le_add {a b c d : Z} (h1 : Le a b) (h2 : Le c d) : Le (a + c) (b + d) := by
  show a.p + c.p + (b.n + d.n) ≤ b.p + d.p + (a.n + c.n)
  have e1 : a.p + c.p + (b.n + d.n) = (a.p + b.n) + (c.p + d.n) := by nring
  have e2 : b.p + d.p + (a.n + c.n) = (b.p + a.n) + (d.p + c.n) := by nring
  rw [e1, e2]
  exact Nat.add_le_add h1 h2

theorem lt_irrefl (a : Z) : ¬ Lt a a := Nat.lt_irrefl _

theorem le_of_lt {a b : Z} (h : Lt a b) : Le a b := Nat.le_of_lt h

/-- **Nonnegatives are closed under `×`.** -/
theorem mul_nonneg {a b : Z} (ha : Le 0 a) (hb : Le 0 b) : Le 0 (a * b) := by
  have wa : a.p = a.n + (a.p - a.n) := by
    have := witness_of_le ha
    exact (add_sub_of_le' (show a.n ≤ a.p by
      have h : 0 + a.n ≤ a.p + 0 := ha
      rw [Nat.zero_add, Nat.add_zero] at h; exact h)).symm
  have wb : b.p = b.n + (b.p - b.n) := (add_sub_of_le' (show b.n ≤ b.p by
      have h : 0 + b.n ≤ b.p + 0 := hb
      rw [Nat.zero_add, Nat.add_zero] at h; exact h)).symm
  generalize a.p - a.n = x at wa
  generalize b.p - b.n = y at wb
  refine le_of_witness (x * y) ?_
  show a.p * b.p + a.n * b.n + 0 = 0 + (a.p * b.n + b.p * a.n) + x * y
  rw [wa, wb]
  nring

/-! ### The naturals inside -/

theorem ofNat_add (j k : Nat) : Eqv (ofNat (j + k)) (ofNat j + ofNat k) := rfl
theorem ofNat_mul (j k : Nat) : Eqv (ofNat (j * k)) (ofNat j * ofNat k) := by
  show j * k + (j * 0 + k * 0) = j * k + 0 * 0 + 0
  nring

theorem ofNat_le {j k : Nat} (h : j ≤ k) : Le (ofNat j) (ofNat k) := by
  show j + 0 ≤ k + 0
  exact h

theorem ofNat_le_iff {j k : Nat} (h : Le (ofNat j) (ofNat k)) : j ≤ k := h

theorem ofNat_inj {j k : Nat} (h : Eqv (ofNat j) (ofNat k)) : j = k := h

/-! ### Absolute value -/

/-- `|a|`, a natural number. -/
def natAbs (a : Z) : Nat := (a.p - a.n) + (a.n - a.p)

theorem natAbs_of_le {a : Z} (h : a.n ≤ a.p) : a.p = a.n + natAbs a := by
  unfold natAbs
  rw [sub_eq_zero_of_le' h, Nat.add_zero]
  exact (add_sub_of_le' h).symm

theorem natAbs_of_ge {a : Z} (h : a.p ≤ a.n) : a.n = a.p + natAbs a := by
  unfold natAbs
  rw [sub_eq_zero_of_le' h, Nat.zero_add]
  exact (add_sub_of_le' h).symm

theorem natAbs_neg (a : Z) : natAbs (-a) = natAbs a := Nat.add_comm _ _

theorem natAbs_respects {a b : Z} (h : Eqv a b) : natAbs a = natAbs b := by
  cases Nat.lt_or_ge a.p a.n with
  | inl ha =>
    have hb : b.p ≤ b.n := by
      have h' : a.p + b.n = b.p + a.n := h
      cases Nat.lt_or_ge b.n b.p with
      | inl hlt =>
        have h3 : a.p + b.n < a.n + b.p :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha b.n) (Nat.add_le_add_left (Nat.le_of_lt hlt) a.n)
        rw [h', Nat.add_comm b.p] at h3
        exact absurd h3 (Nat.lt_irrefl _)
      | inr h => exact h
    have ea := natAbs_of_ge (Nat.le_of_lt ha)
    have eb := natAbs_of_ge hb
    have s : a.p + b.n = b.p + a.n := h
    rw [ea, eb] at s
    have s' : (a.p + b.p) + natAbs b = (a.p + b.p) + natAbs a := by
      calc (a.p + b.p) + natAbs b = a.p + (b.p + natAbs b) := by nring
        _ = b.p + (a.p + natAbs a) := s
        _ = (a.p + b.p) + natAbs a := by nring
    exact (add_left_cancel' s').symm
  | inr ha =>
    have hb : b.n ≤ b.p := by
      have h' : a.p + b.n = b.p + a.n := h
      cases Nat.lt_or_ge b.p b.n with
      | inl hlt =>
        have h3 : a.n + b.p < a.p + b.n := Nat.lt_of_le_of_lt (Nat.add_le_add_right ha b.p)
          (Nat.add_lt_add_left hlt a.p)
        rw [h', Nat.add_comm b.p] at h3
        exact absurd h3 (Nat.lt_irrefl _)
      | inr h => exact h
    have ea := natAbs_of_le ha
    have eb := natAbs_of_le hb
    have s : a.p + b.n = b.p + a.n := h
    rw [ea, eb] at s
    have s' : (a.n + b.n) + natAbs a = (a.n + b.n) + natAbs b := by
      calc (a.n + b.n) + natAbs a = a.n + natAbs a + b.n := by nring
        _ = b.n + natAbs b + a.n := s
        _ = (a.n + b.n) + natAbs b := by nring
    exact add_left_cancel' s'

end Z

end TDLean.PureReal
