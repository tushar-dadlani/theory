/-
  TDLean.NumberTheory.RSA -- RSA decryption inverts encryption, for EVERY message.

  ORACLE: none. `crypto/RSA.v` contains no RSA: it never states `m^(ed) ≡ m (mod n)`. Its
  headlines `RSA_THEORETICAL` and `FACTORING_WITNESS_EXISTS` repackage
  `TowerConstruction.vanishing_unit` / `limit_is_fixed_point`, and `RSA_DECIDABLE` is excluded
  middle (`classic`); the file's own header says it gives no algorithm. So this module is an
  overtake: the theorem the file is named after.

  STATEMENT. `n = pq` with `p ≠ q` prime, `e d ≡ 1 (mod lcm(p−1, q−1))` (Carmichael's `λ(n)`;
  the textbook `φ(n) = (p−1)(q−1)` is the corollary `rsa_correct_totient`). Then for every
  `m`, coprime to `n` or not, `(m^e)^d ≡ m (mod n)`; for `m < n` decryption returns `m` exactly.

  PROOF. Fermat in `ZMod p` (`ZMod.pow_card_sub_one_eq_one`) handles `p ∤ m`; `p ∣ m` is
  trivial since the exponent is `≥ 1`. The two congruences glue by the CRT
  (`Nat.modEq_and_modEq_iff_modEq_mul`). The coprime-only version that textbooks often state
  is strictly weaker; the non-coprime case is exactly why the prime-by-prime route is needed.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ModEq

namespace TDLean.NumberTheory.RSA

/-- `m^t ≡ m (mod p)` whenever `p − 1 ∣ t − 1` and `t ≥ 1`, for every `m`. -/
theorem pow_modEq_self_of_prime {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hdvd : p - 1 ∣ t - 1)
    (m : ℕ) : m ^ t ≡ m [MOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  obtain ⟨j, hj⟩ := hdvd
  have ht' : t = (p - 1) * j + 1 := by omega
  by_cases hm : (m : ZMod p) = 0
  · rw [hm, zero_pow (by omega)]
  · rw [ht', pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hm, one_pow, one_mul]

/-- The exponent form: `m^t ≡ m (mod pq)` for distinct primes once `p−1, q−1 ∣ t−1`. -/
theorem pow_modEq_self {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ht : 1 ≤ t)
    (h₁ : p - 1 ∣ t - 1) (h₂ : q - 1 ∣ t - 1) (m : ℕ) : m ^ t ≡ m [MOD p * q] :=
  (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).2 hpq)).1
    ⟨pow_modEq_self_of_prime hp ht h₁ m, pow_modEq_self_of_prime hq ht h₂ m⟩

/-- **RSA correctness** with the Carmichael exponent `λ(pq) = lcm(p−1, q−1)`: if
  `e d mod λ = 1` then decryption inverts encryption on every residue. -/
theorem rsa_correct {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (m : ℕ) : (m ^ e) ^ d ≡ m [MOD p * q] := by
  set L := Nat.lcm (p - 1) (q - 1)
  have ht : 1 ≤ e * d := by
    rcases Nat.eq_zero_or_pos (e * d) with h | h
    · rw [h, Nat.zero_mod] at hed; omega
    · exact h
  have hL : L ∣ e * d - 1 := ⟨e * d / L, by have := Nat.div_add_mod (e * d) L; omega⟩
  rw [← pow_mul]
  exact pow_modEq_self hp hq hpq ht ((Nat.dvd_lcm_left _ _).trans hL)
    ((Nat.dvd_lcm_right _ _).trans hL) m

/-- The textbook form with `φ(pq) = (p−1)(q−1)`: a corollary, since `λ ∣ φ`. -/
theorem rsa_correct_totient {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % ((p - 1) * (q - 1)) = 1) (m : ℕ) : (m ^ e) ^ d ≡ m [MOD p * q] := by
  have ht : 1 ≤ e * d := by
    rcases Nat.eq_zero_or_pos (e * d) with h | h
    · rw [h, Nat.zero_mod] at hed; omega
    · exact h
  have hφ : (p - 1) * (q - 1) ∣ e * d - 1 :=
    ⟨e * d / ((p - 1) * (q - 1)), by have := Nat.div_add_mod (e * d) ((p - 1) * (q - 1)); omega⟩
  rw [← pow_mul]
  exact pow_modEq_self hp hq hpq ht ((Dvd.intro _ rfl).trans hφ) ((Dvd.intro_left _ rfl).trans hφ) m

/-- For a message `m < pq`, decryption returns exactly `m`. -/
theorem rsa_decrypt_encrypt {p q e d m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (hm : m < p * q) :
    ((m ^ e % (p * q)) ^ d) % (p * q) = m := by
  have h := rsa_correct hp hq hpq hed m
  rw [Nat.ModEq, Nat.mod_eq_of_lt hm] at h
  rw [← Nat.pow_mod, h]

end TDLean.NumberTheory.RSA
