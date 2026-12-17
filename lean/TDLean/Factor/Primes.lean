/-
  TDLean.Factor.Primes -- **a choice-free enumeration of the primes** (handoff §3, item A3).

  Mathlib's `Nat.minFac` and `Nat.Prime.dvd_mul` depend on `Classical.choice`, so the toolkit is
  rebuilt here from `Nat.prime_def_lt`, gcd and bounded search:
  * `bfind`: the least witness of a Boolean predicate in a range (`bfind_spec`, `bfind_least`);
  * `primeB`, `primeB_iff`: a Boolean primality test equivalent to `Nat.Prime`;
  * `prime_dvd_mul`: Euclid's lemma, choice-free;
  * `ldiv`, `ldiv_prime`: the least divisor `≥ 2` is prime; `exists_prime_gt`: a prime in `(n, n!+1]`;
  * `nextPrime`: the least prime above `n`; `nthPrime`: `p₀ = 2`, `pᵢ₊₁ = nextPrime pᵢ`;
  * `nthPrime_prime`, `nthPrime_strictMono`, `nthPrime_injective`, and **exhaustion**
    `nthPrime_surj : p.Prime → ∃ i, nthPrime i = p`.

  The search, the test, the enumeration and their proofs over `EuclidLoop.IsPrime` are in
  `TDLean.Factor.PrimesCore` (no Mathlib); this file states them over Mathlib's `Nat.Prime`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.PrimesCore
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic

namespace TDLean.Factor

open TDLean.Factor.EuclidLoop (IsPrime fact)

/-- The loop's primes are Mathlib's primes (as `EuclidBridge.isPrime_iff`). -/
private theorem isPrime_iff_prime (p : Nat) : IsPrime p ↔ p.Prime := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hd => ?_⟩
    rcases h m hd with e | e
    · exact e
    · omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge d p with hlt | hge
    · exact .inl (h d hlt hd)
    · exact .inr (by omega)

private theorem fact_eq_factorial : ∀ n, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [Nat.factorial_succ, ← fact_eq_factorial n]; rfl

/-! ## Primality, choice-free -/

theorem primeB_iff (k : Nat) : primeB k = true ↔ k.Prime :=
  (primeB_spec k).trans (isPrime_iff_prime k)

/-- **Euclid's lemma**, choice-free. -/
theorem prime_dvd_mul {p a b : Nat} (hp : p.Prime) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  isPrime_dvd_mul ((isPrime_iff_prime p).mpr hp) h

/-! ## The least divisor and a prime above `n` -/

theorem ldiv_prime {N : Nat} (hN : 2 ≤ N) : (ldiv N).Prime := (isPrime_iff_prime _).mp (ldiv_isPrime hN)

/-- **Euclid**: the least divisor of `n! + 1` is a prime above `n`. -/
theorem exists_prime_gt (n : Nat) : (ldiv (n.factorial + 1)).Prime ∧ n < ldiv (n.factorial + 1) ∧
    ldiv (n.factorial + 1) ≤ n.factorial + 1 := by
  rw [← fact_eq_factorial]
  obtain ⟨hp, h1, h2⟩ := exists_isPrime_gt n
  exact ⟨(isPrime_iff_prime _).mp hp, h1, h2⟩

/-! ## The enumeration -/

theorem nextPrime_spec (n : Nat) : (nextPrime n).Prime ∧ n < nextPrime n :=
  ⟨(isPrime_iff_prime _).mp (nextPrime_isPrime n).1, (nextPrime_isPrime n).2⟩

/-- No prime lies strictly between `n` and `nextPrime n`. -/
theorem nextPrime_least {n q : Nat} (h1 : n < q) (h2 : q < nextPrime n) : ¬ q.Prime := fun hq =>
  nextPrime_least_core h1 h2 ((isPrime_iff_prime q).mpr hq)

theorem nthPrime_prime : ∀ i, (nthPrime i).Prime := fun i => (isPrime_iff_prime _).mp (nthPrime_isPrime i)

/-- **Exhaustion**: every prime is some `pᵢ`. -/
theorem nthPrime_surj {p : Nat} (hp : p.Prime) : ∃ i, nthPrime i = p :=
  nthPrime_surj_core ((isPrime_iff_prime p).mpr hp)

end TDLean.Factor
