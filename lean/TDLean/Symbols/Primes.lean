/-
  TDLean.Symbols.Primes -- what 2 · 3 = 6 says about primes, and two corrected Rocq claims.

  The repository has no construction of the primes from symbols (LEDGER.md §3.4): every
  Rocq notion of prime is the standard one, written out. What the symbol ladder does give is
  the arithmetic of 2 and 3, i.e. of ℤ/6 (`Triangle.lean`), and that constrains primes:

  * `00-foundations/set_witnessing.v : resonant_iff_position` -- coprime to 2 and 3 iff
    `≡ 1, 5 (mod 6)`; hence every prime `p > 3` is `≡ ±1 (mod 6)` (`prime_mod_six`).
  * `set_witnessing.v : fermat_resonance_position` -- "every Fermat number is `≡ 5 (mod 6)`".
    **False at `n = 0`**: `F₀ = 3`. It rests on the Admitted `pow2_exp2_mod3`, false at the
    same point (`2¹ mod 3 = 2`). True for `n ≥ 1` (`fermat_mod_six`).
  * `03-symbol-triangle/FanoGeneratingFunction.v : W_div_7` -- "`7 ∣ Σ_{k=1}^{7} kⁿ` for all
    `n ≥ 1`", an `Axiom`. **False**: it fails exactly when `6 ∣ n` (`W_div_7_false`, `W 6`).
    The correct statement is `7 ∣ W n ↔ 6 ∤ n` for `n ≥ 1` (`W_div_seven_iff`) -- Fermat's
    little theorem, which the axiom's own comment invokes and then misapplies.
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Symbols.Primes

/-! ## Resonance: the units of ℤ/6 -/

/-- ORACLE: 00-foundations/set_witnessing.v : is_resonant, verbatim. -/
def IsResonant (n : ℕ) : Prop := n % 2 ≠ 0 ∧ n % 3 ≠ 0

/-- ORACLE: set_witnessing.v : resonance_position, verbatim. -/
def ResonancePosition (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 5

/-- ORACLE: set_witnessing.v : resonant_iff_position, verbatim. -/
theorem resonant_iff_position (n : ℕ) : IsResonant n ↔ ResonancePosition n :=
  ⟨fun ⟨h1, h2⟩ => by unfold ResonancePosition; omega, fun h => by
    unfold IsResonant
    unfold ResonancePosition at h
    cases h with
    | inl h => exact ⟨by omega, by omega⟩
    | inr h => exact ⟨by omega, by omega⟩⟩

/-- Every prime above 3 sits at a resonance position: `p ≡ ±1 (mod 6)`. Not in Rocq; the
  honest form of "2 and 3 generate the wheel the primes live on". -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := fun h =>
    by rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h3' : p % 3 ≠ 0 := fun h =>
    by rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  exact (resonant_iff_position p).1 ⟨h2, h3'⟩

/-! ## Fermat numbers -/

/-- ORACLE: set_witnessing.v : exp2, verbatim. -/
def exp2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * exp2 k

theorem exp2_eq (n : ℕ) : exp2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [exp2, ih, pow_succ, mul_comm]

/-- ORACLE: set_witnessing.v : fermat_number, verbatim (`2^(2^n) + 1`, = mathlib's
  `Nat.fermatNumber`). -/
def fermatNumber (n : ℕ) : ℕ := 2 ^ exp2 n + 1

/-- ORACLE: set_witnessing.v : pow2_exp2_mod3 -- Admitted there, and false at `n = 0`. -/
theorem pow2_exp2_mod3_false : ¬ ∀ n, 2 ^ exp2 n % 3 = 1 := fun h => by
  have := h 0; simp [exp2] at this

/-- ORACLE: set_witnessing.v : fermat_resonance_position -- false as stated: `F₀ = 3`. -/
theorem fermat_resonance_position_false : ¬ ∀ n, fermatNumber n % 6 = 5 := fun h => by
  have := h 0; simp [fermatNumber, exp2] at this

theorem four_pow_mod_six (k : ℕ) : 4 ^ (k + 1) % 6 = 4 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- ORACLE: set_witnessing.v : fermat_resonance_position, corrected to `n ≥ 1`:
  `2^(2^n) = 4^(2^(n−1))` and `4^j ≡ 4 (mod 6)` for `j ≥ 1`. -/
theorem fermat_mod_six (n : ℕ) (hn : 1 ≤ n) : fermatNumber n % 6 = 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = j + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  have : 2 ^ exp2 (m + 1) = 4 ^ (j + 1) := by
    rw [exp2_eq, pow_succ, ← hj, mul_comm, pow_mul]; norm_num
  rw [fermatNumber, this, Nat.add_mod, four_pow_mod_six]

/-! ## The power sum `W n = 1ⁿ + ⋯ + 7ⁿ` -/

/-- ORACLE: 03-symbol-triangle/FanoGeneratingFunction.v : W, verbatim. -/
def W (n : ℕ) : ℕ := 1 ^ n + 2 ^ n + 3 ^ n + 4 ^ n + 5 ^ n + 6 ^ n + 7 ^ n

/-- ORACLE: FanoGeneratingFunction.v : W_div_7 -- an `Axiom` there, and false:
  `W 6 = 184820 ≡ 6 (mod 7)`. -/
theorem W_div_7_false : ¬ ∀ n, 1 ≤ n → W n % 7 = 0 := fun h => by
  exact absurd (h 6 (by decide)) (by decide)

/-- `W` has period 6 mod 7 from `n = 1` on: `k⁶ ≡ 1` for `k = 1, …, 6` and `7ⁿ ≡ 0`. -/
theorem W_add_six (n : ℕ) (hn : 1 ≤ n) : (W (n + 6) : ZMod 7) = W n := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  have e2 : (2 : ZMod 7) ^ 6 = 1 := by decide
  have e3 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have e4 : (4 : ZMod 7) ^ 6 = 1 := by decide
  have e5 : (5 : ZMod 7) ^ 6 = 1 := by decide
  have e6 : (6 : ZMod 7) ^ 6 = 1 := by decide
  have hz : (0 : ZMod 7) ^ n = 0 := zero_pow (by omega)
  simp only [W]
  push_cast
  rw [h7]
  simp only [pow_add, e2, e3, e4, e5, e6, one_pow, mul_one, hz, zero_mul]

/-- ORACLE: FanoGeneratingFunction.v : W_div_7, corrected: for `n ≥ 1`,
  `7 ∣ 1ⁿ + ⋯ + 7ⁿ ↔ 6 ∤ n`. -/
theorem W_div_seven_iff (n : ℕ) (hn : 1 ≤ n) : 7 ∣ W n ↔ ¬ 6 ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, hn, ih with
    | 0, hn, _ => exact absurd hn (by decide)
    | 1, _, _ => decide
    | 2, _, _ => decide
    | 3, _, _ => decide
    | 4, _, _ => decide
    | 5, _, _ => decide
    | 6, _, _ => decide
    | m + 7, _, ih =>
      have e := TDLean.NumberTheory.ZModChoiceFree.natCast_eq_zero_iff
      rw [show m + 7 = (m + 1) + 6 from rfl, ← e, W_add_six (m + 1) (by omega), e,
        ih (m + 1) (by omega) (by omega)]
      exact ⟨fun h h' => h (by omega), fun h h' => h (by omega)⟩

end TDLean.Symbols.Primes
