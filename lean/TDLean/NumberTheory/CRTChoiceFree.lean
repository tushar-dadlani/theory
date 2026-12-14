import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# The Chinese remainder theorem on `ℕ`, without `Classical.choice`

mathlib's `Nat.chineseRemainder` is a subtype whose proof component uses `Classical.choice`, so
every proof that takes a solution from it inherits choice. Here the solution is written down
from the Bézout coefficients (`Nat.gcd_eq_gcd_ab`, choice-free) and checked with core `Int`
lemmas.
-/

namespace TDLean.NumberTheory.CRTChoiceFree

/-- For coprime `m, n > 0` and any `a, b` there is `t < m * n` with `t ≡ a (mod m)` and
  `t ≡ b (mod n)`. -/
theorem exists_crt {m n : ℕ} (hco : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) (a b : ℕ) :
    ∃ t, t < m * n ∧ t % m = a % m ∧ t % n = b % n := by
  have hg := Nat.gcd_eq_gcd_ab m n
  rw [Nat.Coprime.gcd_eq_one hco] at hg
  change (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n at hg
  have hmn : (0 : ℤ) < (m : ℤ) * (n : ℤ) := Int.mul_pos (by omega) (by omega)
  -- `T = a n y + b m x ≡ a (mod m)` and `≡ b (mod n)`, since `m x + n y = 1`
  let T : ℤ := (a : ℤ) * n * Nat.gcdB m n + (b : ℤ) * m * Nat.gcdA m n
  have hTm : T = a + m * ((b : ℤ) * Nat.gcdA m n - a * Nat.gcdA m n) := by
    simp only [T]; linear_combination (-(a : ℤ)) * hg
  have hTn : T = b + n * ((a : ℤ) * Nat.gcdB m n - b * Nat.gcdB m n) := by
    simp only [T]; linear_combination (-(b : ℤ)) * hg
  have h0 : 0 ≤ T % ((m : ℤ) * n) := Int.emod_nonneg _ (Int.ne_of_gt hmn)
  refine ⟨(T % ((m : ℤ) * n)).toNat, ?_, ?_, ?_⟩
  · have h3 := Int.emod_lt_of_pos T hmn
    have h4 : ((T % ((m : ℤ) * n)).toNat : ℤ) = T % ((m : ℤ) * n) := Int.toNat_of_nonneg h0
    have h5 : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := Int.natCast_mul m n
    exact Int.ofNat_lt.1 (by rw [h4, h5]; exact h3)
  · have h1 : ((T % ((m : ℤ) * n)) % m) = (a : ℤ) % m := by
      rw [Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _), hTm, Int.add_mul_emod_self_left]
    have h2 : (((T % ((m : ℤ) * n)).toNat % m : ℕ) : ℤ) = ((a % m : ℕ) : ℤ) := by
      rw [Int.natCast_mod, Int.natCast_mod, Int.toNat_of_nonneg h0, h1]
    exact Int.ofNat.inj h2
  · have h1 : ((T % ((m : ℤ) * n)) % n) = (b : ℤ) % n := by
      rw [Int.emod_emod_of_dvd _ (Int.dvd_mul_left _ _), hTn, Int.add_mul_emod_self_left]
    have h2 : (((T % ((m : ℤ) * n)).toNat % n : ℕ) : ℤ) = ((b % n : ℕ) : ℤ) := by
      rw [Int.natCast_mod, Int.natCast_mod, Int.toNat_of_nonneg h0, h1]
    exact Int.ofNat.inj h2

end TDLean.NumberTheory.CRTChoiceFree
