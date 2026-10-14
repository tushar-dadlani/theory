/-
  TDLean.Spectral.BitCountContrast

  ORACLE: spectral-theory/BitCountContrast.v

  What is proved. The cumulative binomial count `N_bit n E = Σ_{k ≤ E} C(n,k)` is monotone
  in `E`, constant for `E ≥ n`, bounded by `N_bit n n` (`= 2^n`, `N_bit_self`), hence not
  unbounded; so it equals no unbounded `ℕ → ℕ` function, in particular not the identity.
  `N_bit 3 E = 8` for `E ≥ 3`.

  mathlib identifications.
  * `N_bit n E = Σ k ∈ range (E+1), n.choose k` (`N_bit_eq_sum`); `N_bit n n = 2^n` is
    `Nat.sum_range_choose` (`N_bit_self`), which the Rocq file only states in a comment.
  * `unbounded g ↔ ¬ BddAbove (Set.range g)` (`unbounded_iff_not_bddAbove`); `N_bit n` is
    eventually constant
    (`N_bit_eventually_const`, a `Filter.EventuallyEq` at `atTop`).

  Findings.
  * Correct, and honest about scope: nothing about ζ or its zero-counting function is
    formalised. "unlike zeta" in `bit_count_bounded_unlike_zeta` is the trivial fact that a
    bounded function differs from any unbounded one; the zero count enters only as a
    hypothetical unbounded `g`.
  * `N_bit3_cap` is a finite evaluation, generalised by `N_bit_self`.
  No `Admitted`. All 10 Coq results have counterparts below.
-/
import TDLean.Spectral.BitDensity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Bounds.Basic

namespace TDLean.Spectral.BitCountContrast

open TDLean.Spectral.BitDensity Finset Filter

/-- The cumulative bit count, transcribed verbatim. -/
def N_bit (n : ℕ) : ℕ → ℕ
  | 0 => binomial n 0
  | E + 1 => N_bit n E + binomial n (E + 1)

/-- Agreement with mathlib: a partial sum of a row of Pascal's triangle. -/
theorem N_bit_eq_sum (n E : ℕ) : N_bit n E = ∑ k ∈ range (E + 1), n.choose k := by
  induction E with
  | zero => simp [N_bit, binomial_eq_choose]
  | succ E ih => rw [N_bit, ih, Finset.sum_range_succ _ (E + 1), binomial_eq_choose]

/-- The total number of `n`-bit states: `N_bit n n = 2^n`. -/
theorem N_bit_self (n : ℕ) : N_bit n n = 2 ^ n := by
  rw [N_bit_eq_sum]; exact Nat.sum_range_choose n

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit_monotone. -/
theorem N_bit_monotone (n : ℕ) {E E' : ℕ} (h : E ≤ E') : N_bit n E ≤ N_bit n E' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [N_bit]; omega)

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit_saturates. -/
theorem N_bit_saturates (n : ℕ) {E : ℕ} (h : n ≤ E) : N_bit n E = N_bit n n := by
  induction h with
  | refl => rfl
  | step hm ih =>
    have hm' : n ≤ _ := hm
    rw [N_bit, binom_gt _ _ (by omega), ih, Nat.add_zero]

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit_bounded. -/
theorem N_bit_bounded (n E : ℕ) : N_bit n E ≤ N_bit n n := by
  rcases le_total E n with h | h
  · exact N_bit_monotone n h
  · rw [N_bit_saturates n h]

/-- An `ℕ`-valued counting function exceeding every bound. -/
def unbounded (g : ℕ → ℕ) : Prop := ∀ M, ∃ E, M < g E

theorem unbounded_iff_not_bddAbove (g : ℕ → ℕ) : unbounded g ↔ ¬ BddAbove (Set.range g) := by
  simp [unbounded, BddAbove, upperBounds, Set.Nonempty, not_exists, not_forall]

/-- `N_bit n` is eventually constant (equal to `2^n`). -/
theorem N_bit_eventually_const (n : ℕ) : N_bit n =ᶠ[atTop] fun _ => 2 ^ n := by
  filter_upwards [eventually_ge_atTop n] with E hE
  rw [N_bit_saturates n hE, N_bit_self]

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit_not_unbounded. -/
theorem N_bit_not_unbounded (n : ℕ) : ¬ unbounded (N_bit n) := fun h => by
  obtain ⟨E, hE⟩ := h (N_bit n n)
  exact absurd (N_bit_bounded n E) (by omega)

/-- ORACLE: spectral-theory/BitCountContrast.v : bit_count_differs_from_unbounded. -/
theorem bit_count_differs_from_unbounded (n : ℕ) (g : ℕ → ℕ) (hg : unbounded g) :
    ¬ ∀ E, N_bit n E = g E := fun h =>
  N_bit_not_unbounded n (by simpa [show N_bit n = g from funext h] using hg)

/-- ORACLE: spectral-theory/BitCountContrast.v : id_unbounded. -/
theorem id_unbounded : unbounded fun E => E := fun M => ⟨M + 1, Nat.lt_succ_self M⟩

/-- ORACLE: spectral-theory/BitCountContrast.v : bit_count_not_linear. -/
theorem bit_count_not_linear (n : ℕ) : ¬ ∀ E, N_bit n E = E :=
  bit_count_differs_from_unbounded n _ id_unbounded

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit3_cap. Finite evaluation; see
`N_bit_self` for every `n`. -/
theorem N_bit3_cap : N_bit 3 3 = 8 := by rw [N_bit_self]; norm_num

/-- ORACLE: spectral-theory/BitCountContrast.v : N_bit3_saturates. -/
theorem N_bit3_saturates (E : ℕ) (h : 3 ≤ E) : N_bit 3 E = 8 := by
  rw [N_bit_saturates 3 h, N_bit3_cap]

/-- ORACLE: spectral-theory/BitCountContrast.v : bit_count_bounded_unlike_zeta.
Nothing about ζ is involved: the last two clauses say a bounded function differs from any
unbounded one. -/
theorem bit_count_bounded_unlike_zeta :
    (∀ n E E', E ≤ E' → N_bit n E ≤ N_bit n E')
    ∧ (∀ n E, n ≤ E → N_bit n E = N_bit n n)
    ∧ (∀ n E, N_bit n E ≤ N_bit n n)
    ∧ (∀ n, ¬ unbounded (N_bit n))
    ∧ (∀ n g, unbounded g → ¬ ∀ E, N_bit n E = g E)
    ∧ (∀ n, ¬ ∀ E, N_bit n E = E) :=
  ⟨fun n _ _ h => N_bit_monotone n h, fun n _ h => N_bit_saturates n h, N_bit_bounded,
    N_bit_not_unbounded, bit_count_differs_from_unbounded, bit_count_not_linear⟩

end TDLean.Spectral.BitCountContrast
