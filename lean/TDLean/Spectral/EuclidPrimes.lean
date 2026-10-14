/-
  TDLean.Spectral.EuclidPrimes

  ORACLE: spectral-theory/EuclidPrimes.v

  WHAT IS PROVED. Euclid's theorem: for every `m` there is a prime `p > m`
  (`euclid_primes`), via a prime divisor of `m! + 1` (`nat_prime_divisor`), using that every
  `k ∈ [1, n]` divides `n!` (`divide_fact`) and the `ℕ`/`ℤ` divisibility bridge
  (`Zdiv_nat`). All 4 Rocq results are ported.

  TRANSCRIPTION. Rocq's `prime (Z.of_nat p)` ↦ `PrimeFactorizationN.ZPrime (p : ℤ)`, which is
  `Nat.Prime p` (`zprime_natCast_iff`); `Nat.divide` ↦ `∣`; `fact` ↦ `Nat.factorial`.

  MATHLIB IDENTIFICATIONS. `divide_fact` is `Nat.dvd_factorial`; `Zdiv_nat` is
  `Int.natCast_dvd_natCast`; `euclid_primes` is `Nat.exists_infinite_primes` (with a strict
  inequality), and its set form is `Nat.infinite_setOf_prime` (`setOf_prime_infinite`).

  FINDINGS. All true and correctly stated. Rocq "Closed under the global context"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeFactorizationExists
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite

namespace TDLean.Spectral.EuclidPrimes

open TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.PrimeFactorizationExists

/-- Rocq's `prime (Z.of_nat p)` is `Nat.Prime p`. -/
theorem zprime_natCast_iff (p : ℕ) : ZPrime (p : ℤ) ↔ p.Prime := by
  constructor
  · rintro ⟨h, -⟩; exact Nat.prime_iff_prime_int.mpr h
  · intro h; exact ⟨Nat.prime_iff_prime_int.mp h, by exact_mod_cast h.pos⟩

/-- ORACLE: spectral-theory/EuclidPrimes.v : divide_fact.
Every `k ∈ [1, n]` divides `n!` (`Nat.dvd_factorial`). -/
theorem divide_fact (n k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : k ∣ n.factorial :=
  Nat.dvd_factorial hk.1 hk.2

/-- ORACLE: spectral-theory/EuclidPrimes.v : Zdiv_nat.
Divisibility of naturals in `ℤ` is divisibility in `ℕ`. -/
theorem Zdiv_nat (a b : ℕ) (h : (a : ℤ) ∣ (b : ℤ)) : a ∣ b :=
  Int.natCast_dvd_natCast.mp h

/-- ORACLE: spectral-theory/EuclidPrimes.v : nat_prime_divisor.
Every `n ≥ 2` has a prime divisor. -/
theorem nat_prime_divisor (n : ℕ) (hn : 2 ≤ n) : ∃ p : ℕ, ZPrime (p : ℤ) ∧ p ∣ n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  exact ⟨p, (zprime_natCast_iff p).mpr hp, hpd⟩

/-- ORACLE: spectral-theory/EuclidPrimes.v : euclid_primes.
For every `m` there is a prime `p > m`; proved by the Rocq route (a prime divisor of
`m! + 1`). -/
theorem euclid_primes (m : ℕ) : ∃ p : ℕ, ZPrime (p : ℤ) ∧ m < p := by
  obtain ⟨p, hp, hpd⟩ := nat_prime_divisor (m.factorial + 1)
    (by have := Nat.factorial_pos m; omega)
  refine ⟨p, hp, ?_⟩
  have hp2 : 2 ≤ p := ((zprime_natCast_iff p).mp hp).two_le
  by_contra hle
  push_neg at hle
  have hf : p ∣ m.factorial := divide_fact m p ⟨by omega, hle⟩
  have h1 : p ∣ 1 := (Nat.dvd_add_right hf).mp hpd
  have := Nat.le_of_dvd one_pos h1
  omega

/-- `euclid_primes` is mathlib's `Nat.exists_infinite_primes` (strict form). -/
theorem euclid_primes_mathlib (m : ℕ) : ∃ p : ℕ, p.Prime ∧ m < p := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (m + 1)
  exact ⟨p, hpp, by omega⟩

/-- The set of primes is infinite (`Nat.infinite_setOf_prime`), from `euclid_primes`. -/
theorem setOf_prime_infinite : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨m, hm⟩ => by
    obtain ⟨p, hp, hmp⟩ := euclid_primes m
    exact absurd (hm ((zprime_natCast_iff p).mp hp)) (not_le.mpr hmp)

end TDLean.Spectral.EuclidPrimes
