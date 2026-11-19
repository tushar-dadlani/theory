/-
  TDLean.PureReal.PHasseQuad -- **H481: a quadratic that is nonnegative on the integers has a small linear
  coefficient, with no axioms at all** (move 12, the last step of Manin's proof of Hasse's bound).

  Manin's proof ends with `d_n = n² + a·n + p ≥ 0` for every integer `n` (a degree is nonnegative) and concludes
  `a² ≤ 4p`. In `Nat`, with `m = |a|` and the sign absorbed into the choice `n ≥ 0` or `n ≤ 0`:
  * **`Hasse.quad_le`**: if `m·n ≤ n² + p` for every `n : Nat`, then `m² ≤ 4p + 1`;
  * **`Hasse.quad_le_odd`**: if moreover `p` is odd, then `m² ≤ 4p` (the case `m² = 4p + 1` would force
    `p = k(k + 1)`, which is even);
  * `Hasse.parity`, `Hasse.pron_even`: every natural number is `2k` or `2k + 1`; `k² + k` is even.
  Only the evaluation at `n = ⌊m/2⌋` is used. This is the integer form of "the discriminant `a² − 4p` of a
  positive semidefinite binary quadratic form is `≤ 0`"; it is where the positivity of Manin's proof is spent.

  Guards: `TDLean/Audit/PureRealWave581.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.NatRing

set_option autoImplicit false

namespace TDLean.PureReal

namespace Hasse

/-- Every natural number is even or odd (data-free `Or`). -/
theorem parity : ∀ m : Nat, (∃ k, m = 2 * k) ∨ (∃ k, m = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 =>
    match parity m with
    | Or.inl ⟨k, hk⟩ => Or.inr ⟨k, by rw [hk]⟩
    | Or.inr ⟨k, hk⟩ => Or.inl ⟨k + 1, by rw [hk]; nring⟩

/-- `k² + k` is even. -/
theorem pron_even (k : Nat) : ∃ s, k * k + k = 2 * s :=
  match parity k with
  | Or.inl ⟨i, hi⟩ => ⟨2 * i * i + i, by rw [hi]; nring⟩
  | Or.inr ⟨i, hi⟩ => ⟨(2 * i + 1) * (i + 1), by rw [hi]; nring⟩

/-- Cancel a common summand on the left. -/
theorem le_cancel_left {x y : Nat} : ∀ {c : Nat}, c + x ≤ c + y → x ≤ y
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact le_cancel_left (Nat.le_of_succ_le_succ h)

/-- **A quadratic nonnegative on `ℕ` has a small linear coefficient**: `m·n ≤ n² + p` for all `n` gives
`m² ≤ 4p + 1`. -/
theorem quad_le {m p : Nat} (h : ∀ n : Nat, m * n ≤ n * n + p) : m * m ≤ 4 * p + 1 :=
  match parity m with
  | Or.inl ⟨k, hk⟩ => by
    have h1 : k * k + k * k ≤ k * k + p := by
      have e : m * k = k * k + k * k := by rw [hk]; nring
      rw [← e]; exact h k
    have h2 : k * k ≤ p := le_cancel_left h1
    have e2 : m * m = 4 * (k * k) := by rw [hk]; nring
    rw [e2]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 h2) (Nat.le_succ _)
  | Or.inr ⟨k, hk⟩ => by
    have h1 : k * k + (k * k + k) ≤ k * k + p := by
      have e : m * k = k * k + (k * k + k) := by rw [hk]; nring
      rw [← e]; exact h k
    have h2 : k * k + k ≤ p := le_cancel_left h1
    have e2 : m * m = 4 * (k * k + k) + 1 := by rw [hk]; nring
    rw [e2]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 4 h2)

/-- `2s ≤ 2j + 1` gives `s ≤ j`. -/
theorem half_le {s j : Nat} (h : 2 * s ≤ 2 * j + 1) : s ≤ j :=
  match Nat.lt_or_ge s (j + 1) with
  | Or.inl hl => Nat.le_of_lt_succ hl
  | Or.inr hg => by
    have h3 : 2 * (j + 1) ≤ 2 * j + 1 := Nat.le_trans (Nat.mul_le_mul_left 2 hg) h
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by nring
    rw [e] at h3
    exact absurd h3 (Nat.not_succ_le_self _)

/-- **The odd case**: for odd `p`, `m·n ≤ n² + p` for all `n` gives `m² ≤ 4p`. -/
theorem quad_le_odd {m p j : Nat} (hp : p = 2 * j + 1) (h : ∀ n : Nat, m * n ≤ n * n + p) : m * m ≤ 4 * p :=
  match parity m with
  | Or.inl ⟨k, hk⟩ => by
    have h1 : k * k + k * k ≤ k * k + p := by
      have e : m * k = k * k + k * k := by rw [hk]; nring
      rw [← e]; exact h k
    have h2 : k * k ≤ p := le_cancel_left h1
    have e2 : m * m = 4 * (k * k) := by rw [hk]; nring
    rw [e2]
    exact Nat.mul_le_mul_left 4 h2
  | Or.inr ⟨k, hk⟩ => by
    have h1 : k * k + (k * k + k) ≤ k * k + p := by
      have e : m * k = k * k + (k * k + k) := by rw [hk]; nring
      rw [← e]; exact h k
    have h2 : k * k + k ≤ p := le_cancel_left h1
    match pron_even k with
    | ⟨s, hs⟩ =>
      have h3 : 2 * s ≤ 2 * j + 1 := by rw [← hs, ← hp]; exact h2
      have h4 : s ≤ j := half_le h3
      have e2 : m * m = 4 * (k * k + k) + 1 := by rw [hk]; nring
      rw [e2, hs, hp]
      have h5 : 4 * (2 * s) + 1 ≤ 4 * (2 * j) + 1 :=
        Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 h4))
      have e3 : 4 * (2 * j + 1) = (4 * (2 * j) + 1) + 3 := by nring
      rw [e3]
      exact Nat.le_trans h5 (Nat.le_add_right _ 3)

end Hasse

end TDLean.PureReal
