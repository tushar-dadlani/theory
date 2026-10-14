/-
  TDLean.Spectral.BitDensity

  ORACLE: spectral-theory/BitDensity.v

  What the Rocq file proves. A hand-rolled Pascal recursion `binomial`, renamed `dos n k`
  ("density of states at energy k on the n-bit cube"), with
  * `binom_0_r`, `binom_gt`, `binom_diag` (boundary values);
  * `dos_symmetric`: `k ≤ n → C(n,k) = C(n,n-k)`;
  * `complement_involutive` / `complement_fixed_iff`: `n-(n-k) = k` and `n-k = k ↔ n = 2k`
    for `k ≤ n` (truncated-subtraction arithmetic);
  * `cube3_dos`, `cube3_total`, `cube3_peak`: evaluations at `n = 3`;
  * `bit_density_symmetric_about_half`: the conjunction of the above.

  mathlib identifications.
  * `binomial = Nat.choose` (`binomial_eq_choose`), so `dos_symmetric` is `Nat.choose_symm`.
  * The "density of states" reading is made literal here, which the Rocq file never does:
    `dos n k` is the number of `k`-subsets of `Fin n`, i.e. of `n`-bit states of Hamming
    weight `k` (`dos_eq_card_weight`, via `Finset.card_powersetCard`), and the complement
    involution on states is a bijection weight `k` ↔ weight `n-k` (`complEquiv_weight`).
  * `cube3_total` is a single instance; the general statement `Σₖ dos n k = 2^n`
    (`dos_total`, `Nat.sum_range_choose`) is proved.

  Findings.
  * Everything is correct. `cube3_*` are finite evaluations at `n = 3` (honestly named).
  * `complement_fixed_iff`: the "unique fixed point n/2" exists only for even `n`; for odd
    `n` the complement has no fixed weight (`complement_no_fixed_of_odd`). The statement
    as written is correct for all `n`.
  * The analogy with `s ↦ 1 - s` is the file's own interpretation; nothing about ζ is proved.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.BooleanAlgebra.Set

namespace TDLean.Spectral.BitDensity

open Finset

/-- The Rocq Pascal recursion, transcribed verbatim. -/
def binomial : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

/-- The bit density of states. -/
def dos (n k : ℕ) : ℕ := binomial n k

/-- Agreement with mathlib: the Rocq `binomial` is `Nat.choose`. -/
theorem binomial_eq_choose : ∀ n k, binomial n k = n.choose k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
      rw [binomial, binomial_eq_choose n k, binomial_eq_choose n (k + 1), Nat.choose_succ_succ]

theorem dos_eq_choose (n k : ℕ) : dos n k = n.choose k := binomial_eq_choose n k

/-- ORACLE: spectral-theory/BitDensity.v : binom_0_r. -/
theorem binom_0_r (n : ℕ) : binomial n 0 = 1 := by
  cases n <;> rfl

/-- ORACLE: spectral-theory/BitDensity.v : binom_gt. -/
theorem binom_gt (n k : ℕ) (h : n < k) : binomial n k = 0 := by
  rw [binomial_eq_choose]; exact Nat.choose_eq_zero_of_lt h

/-- ORACLE: spectral-theory/BitDensity.v : binom_diag. -/
theorem binom_diag (n : ℕ) : binomial n n = 1 := by
  rw [binomial_eq_choose]; exact Nat.choose_self n

/-- ORACLE: spectral-theory/BitDensity.v : dos_symmetric. `C(n,k) = C(n,n-k)`
    (mathlib `Nat.choose_symm`). -/
theorem dos_symmetric (n k : ℕ) (h : k ≤ n) : dos n k = dos n (n - k) := by
  rw [dos_eq_choose, dos_eq_choose, Nat.choose_symm h]

/-- ORACLE: spectral-theory/BitDensity.v : complement_involutive. -/
theorem complement_involutive (n k : ℕ) (h : k ≤ n) : n - (n - k) = k := by omega

/-- ORACLE: spectral-theory/BitDensity.v : complement_fixed_iff. -/
theorem complement_fixed_iff (n k : ℕ) (_h : k ≤ n) : n - k = k ↔ n = 2 * k := by omega

/-- For odd `n` the complement involution has no fixed weight. -/
theorem complement_no_fixed_of_odd (n k : ℕ) (hn : Odd n) : n - k ≠ k := by
  obtain ⟨m, rfl⟩ := hn; omega

/-- ORACLE: spectral-theory/BitDensity.v : cube3_dos. A finite evaluation at `n = 3`. -/
theorem cube3_dos : [0, 1, 2, 3].map (dos 3) = [1, 3, 3, 1] := by decide

/-- ORACLE: spectral-theory/BitDensity.v : cube3_total. A finite evaluation at `n = 3`;
    see `dos_total` for all `n`. -/
theorem cube3_total : dos 3 0 + dos 3 1 + dos 3 2 + dos 3 3 = 2 ^ 3 := by decide

/-- ORACLE: spectral-theory/BitDensity.v : cube3_peak. A finite evaluation at `n = 3`. -/
theorem cube3_peak : dos 3 0 ≤ dos 3 1 ∧ dos 3 2 ≥ dos 3 3 := by decide

/-- ORACLE: spectral-theory/BitDensity.v : bit_density_symmetric_about_half. -/
theorem bit_density_symmetric_about_half :
    (∀ n k : ℕ, k ≤ n → dos n k = dos n (n - k)) ∧
    (∀ n k : ℕ, k ≤ n → n - (n - k) = k) ∧
    (∀ n k : ℕ, k ≤ n → (n - k = k ↔ n = 2 * k)) ∧
    [0, 1, 2, 3].map (dos 3) = [1, 3, 3, 1] :=
  ⟨dos_symmetric, complement_involutive, complement_fixed_iff, cube3_dos⟩

/-! ### The honest content: states on the `n`-bit cube -/

/-- The general total: `Σ_{k ≤ n} dos n k = 2^n` (the number of `n`-bit states). -/
theorem dos_total (n : ℕ) : ∑ k ∈ range (n + 1), dos n k = 2 ^ n := by
  simp only [dos_eq_choose]; exact Nat.sum_range_choose n

/-- `dos n k` counts `n`-bit states (subsets of `Fin n`) of Hamming weight `k`. -/
theorem dos_eq_card_weight (n k : ℕ) :
    (univ.filter (fun s : Finset (Fin n) => s.card = k)).card = dos n k := by
  have : univ.filter (fun s : Finset (Fin n) => s.card = k) = powersetCard k univ := by
    ext s; simp
  rw [this, dos_eq_choose, card_powersetCard, card_univ, Fintype.card_fin]

/-- The complement involution (flip every bit) as a bundled equivalence of states. -/
def complEquiv (n : ℕ) : Finset (Fin n) ≃ Finset (Fin n) :=
  ⟨compl, compl, compl_compl, compl_compl⟩

/-- Flipping every bit sends weight `k` to weight `n - k`. -/
theorem complEquiv_weight (n : ℕ) (s : Finset (Fin n)) :
    (complEquiv n s).card = n - s.card := by
  simp [complEquiv, card_compl]

end TDLean.Spectral.BitDensity
