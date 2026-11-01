/-
  TDLean.PureReal.Uncountable -- **ℚ is countable and ℝ is uncountable, with no axioms at all**.

  * **ℚ is countable** (`Count.qOf`, `Count.qIdx`, `Count.qOf_qIdx`): an enumeration `qOf : ℕ → Q` with an explicit
    index `qIdx : Q → ℕ` such that `qOf (qIdx q) = q` is a genuine equality. Pairs are walked along anti-diagonals
    (`Count.dec`, a recursion without subtraction or division), `Count.dec_enc` inverts the walk, and a rational is
    four naturals (its numerator and denominator are pairs of naturals in `Z`).
  * **ℝ is uncountable, in the positive form** (`Cantor.cantor`): for every sequence of reals `x : ℕ → R` an
    explicit real `y ∈ [0, 1]` together with, for every `n`, an apartness witness `x n # y` (which of the two is
    smaller, and an index proving it). The construction trisects `[0, 1]`: at step `n` one rational comparison of an
    approximation of `x n` with the midpoint picks the third that keeps away from `x n` (`Cantor.a`); the left
    endpoints are a regular sequence (`Cantor.diag`), and the gap `3⁻ⁿ/16` gives the witness (`Cantor.apart`).
  * **A real apart from every rational** (`Cantor.irr`): the diagonal of the enumeration of ℚ.

  Guards: `TDLean/Audit/UncountableWave1.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Complete

namespace TDLean.PureReal

open Q (invSucc)

/-! ## ℚ is countable -/

namespace Count

/-- One step of the walk along anti-diagonals: `(a, b+1) ↦ (a+1, b)`, and `(a, 0) ↦ (0, a+1)`. -/
def next : Nat × Nat → Nat × Nat
  | (a, 0) => (0, a + 1)
  | (a, b + 1) => (a + 1, b)

/-- The `n`-th pair of the walk. -/
def dec : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => next (dec n)

/-- Triangular numbers `0, 1, 3, 6, …`, by recursion. -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + s + 1

/-- The index of a pair. -/
def enc (a b : Nat) : Nat := tri (a + b) + a

/-- **The walk visits `(a, b)` at `tri (a + b) + a`.** -/
theorem dec_enc : ∀ s a b, a + b = s → dec (tri s + a) = (a, b) := by
  intro s
  induction s with
  | zero =>
    intro a
    cases a with
    | zero => intro b h; have hb : b = 0 := (Nat.zero_add b).symm.trans h; subst hb; rfl
    | succ a => intro b h; exact absurd (h.symm.trans (Nat.succ_add a b)) (Nat.noConfusion)
  | succ s ih =>
    intro a
    induction a with
    | zero =>
      intro b h
      have hb : b = s + 1 := (Nat.zero_add b).symm.trans h
      subst hb
      show next (dec (tri s + s)) = (0, s + 1)
      rw [ih s 0 rfl]; rfl
    | succ a iha =>
      intro b h
      show next (dec (tri (s + 1) + a)) = (a + 1, b)
      rw [iha (b + 1) ((Nat.succ_add a b).symm.trans h)]; rfl

theorem dec_enc' (a b : Nat) : dec (enc a b) = (a, b) := dec_enc (a + b) a b rfl

/-- A rational from two pairs: numerator `p − n`, denominator `dp − dn` when positive (else `0`). -/
def mk (u v : Nat × Nat) : Q :=
  if h : Z.Lt 0 ⟨v.1, v.2⟩ then ⟨⟨u.1, u.2⟩, ⟨v.1, v.2⟩, h⟩ else 0

/-- **The enumeration of ℚ.** -/
def qOf (n : Nat) : Q := mk (dec (dec n).1) (dec (dec n).2)

/-- **The index of a rational.** -/
def qIdx (q : Q) : Nat := enc (enc q.num.p q.num.n) (enc q.den.p q.den.n)

/-- **Every rational is listed**: `qOf (qIdx q) = q`, an equality. -/
theorem qOf_qIdx (q : Q) : qOf (qIdx q) = q := by
  unfold qOf qIdx
  rw [dec_enc', dec_enc', dec_enc']
  exact dif_pos q.pos

end Count

/-! ## ℝ is uncountable -/

namespace Cantor

/-- `p n + 1 = 3ⁿ`. -/
def p : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * p n + 2

/-- The width `3⁻ⁿ`. -/
def w (n : Nat) : Q := invSucc (p n)

theorem w_nonneg (n : Nat) : Q.Le 0 (w n) := Q.invSucc_nonneg _

theorem w_three (n : Nat) : Q.Eqv (w (n + 1) + w (n + 1) + w (n + 1)) (w n) := by
  unfold w; show Q.Eqv (invSucc (3 * p n + 2) + invSucc (3 * p n + 2) + invSucc (3 * p n + 2)) (invSucc (p n))
  pring

theorem w_succ_le (n : Nat) : Q.Le (w (n + 1)) (w n) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_left (Q.add_nonneg (w_nonneg _) (w_nonneg _))) (w_three n)

theorem p_ge : ∀ n, n ≤ p n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_trans (Nat.succ_le_succ (p_ge n))
      (Nat.add_le_add (Nat.le_mul_of_pos_left (p n) (by decide)) (by decide : 1 ≤ 2))

theorem w_le (n : Nat) : Q.Le (w n) (invSucc n) := Q.invSucc_anti (p_ge n)

/-- The approximation index for `x n`: error `3⁻ⁿ/24`. -/
def kk (n : Nat) : Nat := 24 * p n + 23

/-- The gap: `3⁻ⁿ/16`. -/
def g (n : Nat) : Q := invSucc (16 * p n + 15)

/-- The index of the apartness witness. -/
@[irreducible] def wit (n : Nat) : Nat := (n + 1) + (48 * p n + 47)

theorem wit_eq (n : Nat) : wit n = (n + 1) + (48 * p n + 47) := by unfold wit; rfl

section
variable (x : Nat → R)

/-- **The left endpoints**: `[aₙ, aₙ + 3⁻ⁿ]`; step `n` keeps the upper third if the approximation of `x n` is at
  most the midpoint, the lower third otherwise. -/
def a : Nat → Q
  | 0 => 0
  | n + 1 => if Q.Le ((x n).seq (kk n)) (a n + w n * Q.frac 1 1) then a n + (w (n + 1) + w (n + 1)) else a n

theorem alg3 (u v : Q) : Q.Eqv ((u + (v + v)) + v) (u + (v + v + v)) := by pring

theorem step (n : Nat) : Q.Le (a x n) (a x (n + 1)) ∧ Q.Le (a x (n + 1) + w (n + 1)) (a x n + w n) := by
  rw [a]
  cases Q.decLe ((x n).seq (kk n)) (a x n + w n * Q.frac 1 1) with
  | isTrue h =>
    rw [if_pos h]
    exact ⟨Q.le_add_of_nonneg_right (Q.add_nonneg (w_nonneg _) (w_nonneg _)),
      Q.le_of_eqv' (Q.eqv_trans' (alg3 _ _) (Q.add_respects (Q.eqv_refl' _) (w_three n)))⟩
  | isFalse h =>
    rw [if_neg h]
    exact ⟨Q.le_refl _, Q.add_le_add (Q.le_refl _) (w_succ_le n)⟩

/-- **The intervals are nested.** -/
theorem nest (m : Nat) : ∀ k, Q.Le (a x m) (a x (m + k)) ∧ Q.Le (a x (m + k) + w (m + k)) (a x m + w m)
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | k + 1 => ⟨Q.le_trans (nest m k).1 (step x (m + k)).1, Q.le_trans (step x (m + k)).2 (nest m k).2⟩

theorem nest_hi (m k : Nat) : Q.Le (a x (m + k)) (a x m + w m) :=
  Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg _)) (nest x m k).2

theorem le_split : ∀ m n : Nat, (∃ k, n = m + k) ∨ (∃ k, m = n + k)
  | 0, n => Or.inl ⟨n, (Nat.zero_add n).symm⟩
  | m + 1, 0 => Or.inr ⟨m + 1, (Nat.zero_add _).symm⟩
  | m + 1, n + 1 => match le_split m n with
    | Or.inl ⟨k, h⟩ => Or.inl ⟨k, by rw [h, Nat.succ_add]⟩
    | Or.inr ⟨k, h⟩ => Or.inr ⟨k, by rw [h, Nat.succ_add]⟩

theorem reg_le (m n : Nat) (h : ∃ k, n = m + k) : Q.Le (Q.abs (a x m - a x n)) (invSucc m + invSucc n) := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have c0 : Q.Le 0 (invSucc m + invSucc (m + k)) := Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)
  have hm : Q.Le (w m) (invSucc m + invSucc (m + k)) :=
    Q.le_trans (w_le m) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _))
  exact Q.abs_sub_le_of (Q.le_add_of_le (nest x m k).1 c0)
    (Q.le_trans (nest_hi x m k) (Q.add_le_add (Q.le_refl _) hm))

theorem reg_ge (m n : Nat) (h : ∃ k, m = n + k) : Q.Le (Q.abs (a x m - a x n)) (invSucc m + invSucc n) := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have c0 : Q.Le 0 (invSucc (n + k) + invSucc n) := Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)
  have hn : Q.Le (w n) (invSucc (n + k) + invSucc n) :=
    Q.le_trans (w_le n) (Q.le_add_of_nonneg_left (Q.invSucc_nonneg _))
  exact Q.abs_sub_le_of (Q.le_trans (nest_hi x n k) (Q.add_le_add (Q.le_refl _) hn))
    (Q.le_add_of_le (nest x n k).1 c0)

theorem reg (m n : Nat) : Q.Le (Q.abs (a x m - a x n)) (invSucc m + invSucc n) :=
  match le_split m n with
  | Or.inl h => reg_le x m n h
  | Or.inr h => reg_ge x m n h

/-- **The diagonal real**: the limit of the left endpoints. -/
def diag : R := ⟨a x, reg x⟩

theorem lt_add_pos {S c : Q} (h : Q.Lt 0 c) : Q.Lt S (S + c) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv S (0 + S) by pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl S)) (Q.le_of_eqv' (show Q.Eqv (c + S) (S + c) by pring)))

theorem three_e (n : Nat) : Q.Le (invSucc (wit n) + invSucc (wit n) + invSucc (wit n)) (g n) := by
  have e : Q.Le (invSucc (wit n)) (invSucc (48 * p n + 47)) := by
    rw [wit_eq]; exact Q.invSucc_anti (Nat.le_add_left (48 * p n + 47) (n + 1))
  exact Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add e e) e)
    (show Q.Eqv (invSucc (48 * p n + 47) + invSucc (48 * p n + 47) + invSucc (48 * p n + 47)) (invSucc (16 * p n + 15))
      by pring)

theorem gap_up (u : Q) (n : Nat) :
    Q.Eqv (((u + w n * Q.frac 1 1) + invSucc (kk n) + g n) + g n) (u + (w (n + 1) + w (n + 1))) := by
  unfold w kk g; show Q.Eqv _ (u + (invSucc (3 * p n + 2) + invSucc (3 * p n + 2)))
  pring

theorem gap_lo (u : Q) (n : Nat) :
    Q.Eqv (((u + w (n + 1)) + invSucc (kk n) + g n) + g n) (u + w n * Q.frac 1 1) := by
  unfold w kk g; show Q.Eqv (((u + invSucc (3 * p n + 2)) + _ + _) + _) _
  pring

theorem alg_up (q e ε : Q) : Q.Eqv ((q + (e + ε)) + (e + e)) (q + ε + (e + e + e)) := by pring
theorem alg_lo (X e ε : Q) : Q.Eqv ((X + (e + e)) + (ε + e)) (X + ε + (e + e + e)) := by pring

theorem a_wit_lo (n : Nat) : Q.Le (a x (n + 1)) (a x (wit n)) := by rw [wit_eq]; exact (nest x (n + 1) (48 * p n + 47)).1

theorem a_wit_hi (n : Nat) : Q.Le (a x (wit n)) (a x (n + 1) + w (n + 1)) := by rw [wit_eq]; exact nest_hi x (n + 1) (48 * p n + 47)

/-- **The diagonal keeps away from every `x n`**, with the witness. -/
def apart (n : Nat) : R.Apart (x n) (diag x) :=
  match Q.decLe ((x n).seq (kk n)) (a x n + w n * Q.frac 1 1) with
  | isTrue h => Sum.inl ⟨wit n, by
      show Q.Lt ((x n).seq (wit n) + (invSucc (wit n) + invSucc (wit n))) (a x (wit n))
      have ha : a x (n + 1) = a x n + (w (n + 1) + w (n + 1)) := by rw [a, if_pos h]
      have r1 := Q.le_add_of_abs_sub_le ((x n).reg (wit n) (kk n))
      refine Q.lt_of_le_of_lt (Q.add_le_add r1 (Q.le_refl _)) ?_
      refine Q.lt_of_le_of_lt (Q.le_of_eqv' (alg_up _ _ _)) ?_
      refine Q.lt_of_le_of_lt (Q.add_le_add (Q.add_le_add h (Q.le_refl _)) (three_e n)) ?_
      refine Q.lt_of_lt_of_le (lt_add_pos (c := g n) (Q.invSucc_pos _)) ?_
      refine Q.le_trans (Q.le_of_eqv' (gap_up _ n)) ?_
      rw [← ha]
      exact a_wit_lo x n⟩
  | isFalse h => Sum.inr ⟨wit n, by
      show Q.Lt (a x (wit n) + (invSucc (wit n) + invSucc (wit n))) ((x n).seq (wit n))
      have ha : a x (n + 1) = a x n := by rw [a, if_neg h]
      have r2 := Q.le_add_of_abs_sub_le ((x n).reg (kk n) (wit n))
      have hN : Q.Le (a x (wit n)) (a x n + w (n + 1)) := by
        rw [← ha]; exact a_wit_hi x n
      refine Q.lt_of_add_lt_add_right (w := invSucc (kk n) + invSucc (wit n)) (Q.lt_of_lt_of_le ?_ r2)
      refine Q.lt_of_le_of_lt (Q.add_le_add (Q.add_le_add hN (Q.le_refl _)) (Q.le_refl _)) ?_
      refine Q.lt_of_le_of_lt (Q.le_of_eqv' (alg_lo _ _ _)) ?_
      refine Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (three_e n)) ?_
      refine Q.lt_of_lt_of_le (lt_add_pos (c := g n) (Q.invSucc_pos _)) ?_
      exact Q.le_trans (Q.le_of_eqv' (gap_lo _ n)) (Q.le_of_lt (Q.lt_of_not_le h))⟩

theorem diag_nonneg : R.Le (R.ofQ 0) (diag x) := fun n =>
  Q.le_add_of_le (Q.le_trans (show Q.Le 0 (a x 0) from Q.le_refl _)
    (Q.le_of_le_of_eqv (nest x 0 n).1 (Q.eqv_refl' _)) |> fun h => by
      have e : 0 + n = n := Nat.zero_add n
      rw [e] at h; exact h)
    (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n))

theorem diag_le_one : R.Le (diag x) (R.ofQ 1) := fun n => by
  have h := nest_hi x 0 n
  rw [Nat.zero_add] at h
  exact Q.le_add_of_le (Q.le_trans h (Q.le_of_eqv' (show Q.Eqv (0 + invSucc 0) 1 by pring)))
    (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n))

end

/-- **ℝ is uncountable** (Cantor, positive form): every sequence of reals misses an explicit real of `[0, 1]`,
  with an apartness witness at every index. -/
def cantor (x : Nat → R) : (y : R) × ((n : Nat) → R.Apart (x n) y) := ⟨diag x, apart x⟩

/-- **A real apart from every rational**: the diagonal of the enumeration of ℚ. -/
def irr : R := diag fun n => R.ofQ (Count.qOf n)

/-- The witness for a rational `q` sits at its index. -/
def irr_apart (q : Q) : R.Apart (R.ofQ q) irr :=
  (Count.qOf_qIdx q) ▸ apart (fun n => R.ofQ (Count.qOf n)) (Count.qIdx q)

end Cantor

end TDLean.PureReal
