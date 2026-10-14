/-
  TDLean.Spectral.R2Jacobi

  ORACLE: spectral-theory/R2Jacobi.v

  WHAT IS PROVED. Jacobi's two-squares formula `r₂(n) = 4(d₁(n) − d₃(n)) = 4 Σ_{d∣n} χ₄(d)`
  for `n ≥ 1` (`jacobi_full`, `jacobi_two_squares`), by the Rocq file's route: `r₂/4` and
  `Sfun = Σ_{d∣n} chi4 d` are both multiplicative on coprimes (`R2Multiplicative.r2_mult`,
  `JacobiRHS.S_mult`), they agree on prime powers (`r2_ppow_eq_4S`, from the three prime-power
  counts `R2PrimePower.r2_2pow`, `R2PrimePowerSplit.r2_1pow`, `R2PrimePower.r2_3pow`), and
  strong induction peeling the full power `p^v ∥ n` of a prime divisor (`nat_prime_divisor`,
  `nat_padic`) assembles them. Helpers: `gcd_1_l`, `coprime_mul_l`, `gcd_pow_coprime`. All 8
  Rocq results ported, and `jacobi_full` is proved here along the Rocq route (multiplicativity
  of `r₂` itself), not by quoting wave 10.

  REPOSITORY / MATHLIB IDENTIFICATIONS. Wave 10 already proves the theorem by a different
  assembly (Gaussian norm counts per prime type): `JacobiRHS.jacobi_two_squares`, with mathlib's
  `ZMod.χ₄` and the count `Nat.card {(a, b) ∈ ℤ² // a² + b² = n}`. `jacobi_two_squares_card`
  derives that mathlib form from this file's `jacobi_full`; `jacobi_full` is the same statement as
  wave 10's `JacobiRHS.r2_eq_four_mul_Sfun`, so the repository now has two independent proofs.
  `nat_padic` is `Nat.exists_eq_pow_mul_and_not_dvd`; `gcd_pow_coprime` is
  `Nat.Coprime.pow_left`; `coprime_mul_l` is `Nat.Coprime.mul_left`; `nat_prime_divisor` is
  `Nat.exists_prime_and_dvd`.

  FINDINGS. True and correctly stated; nothing vacuous. Rocq `prime (Z.of_nat p)` is
  `p.Prime`; `Nat.even k` is `Even k` (the `if`-forms of `r2_3pow`/`S_prime_pow_3` are matched by
  `Nat.even_iff`). Rocq axiom-free; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiRHS
import TDLean.Spectral.R2Multiplicative
import TDLean.Spectral.R2PrimePower
import TDLean.Spectral.R2PrimePowerSplit
import TDLean.Spectral.R2Count
import TDLean.Spectral.GaussianCoprime
import TDLean.Spectral.PrimeFactorizationExists
import TDLean.Spectral.TwoSquaresFull

namespace TDLean.Spectral.R2Jacobi

open TDLean.Spectral.JacobiRHS (Sfun d1 d3 S_mult S_as_d1d3 S_prime_pow_1 S_prime_pow_2
  S_prime_pow_3)
open TDLean.Spectral.R2Count (r2)

/-! ## §1 a prime divisor and prime-power peeling -/

/-- ORACLE: spectral-theory/R2Jacobi.v : gcd_1_l. -/
theorem gcd_1_l (m : ℕ) : Nat.gcd 1 m = 1 := Nat.gcd_one_left m

/-- ORACLE: spectral-theory/R2Jacobi.v : coprime_mul_l. (`Nat.Coprime.mul_left`.) -/
theorem coprime_mul_l (a b m : ℕ) (ha : Nat.gcd a m = 1) (hb : Nat.gcd b m = 1) :
    Nat.gcd (a * b) m = 1 :=
  Nat.Coprime.mul_left ha hb

/-- ORACLE: spectral-theory/R2Jacobi.v : gcd_pow_coprime. (`Nat.Coprime.pow_left`.) -/
theorem gcd_pow_coprime (v p m : ℕ) (h : Nat.gcd p m = 1) : Nat.gcd (p ^ v) m = 1 :=
  Nat.Coprime.pow_left v h

/-- ORACLE: spectral-theory/R2Jacobi.v : nat_prime_divisor. -/
theorem nat_prime_divisor (n : ℕ) (hn : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n :=
  Nat.exists_prime_and_dvd (by omega)

/-- ORACLE: spectral-theory/R2Jacobi.v : nat_padic. `n = p^v · m'` with `p ∤ m'`. -/
theorem nat_padic (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∃ v m', n = p ^ v * m' ∧ ¬ p ∣ m' ∧ 1 ≤ m' := by
  obtain ⟨v, m', hm', hdec⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p
    hp.ne_one
  refine ⟨v, m', hdec, hm', ?_⟩
  rcases Nat.eq_zero_or_pos m' with h | h
  · subst h; simp at hdec; omega
  · exact h

/-! ## §2 `r₂` and `4·Sfun` agree on prime powers -/

/-- ORACLE: spectral-theory/R2Jacobi.v : r2_ppow_eq_4S. -/
theorem r2_ppow_eq_4S (p k : ℕ) (hp : p.Prime) :
    (r2 ((p : ℤ) ^ k) : ℤ) = 4 * Sfun (p ^ k) := by
  rcases TwoSquaresFull.prime_mod4 p hp with h2 | h1 | h3
  · subst h2
    rw [S_prime_pow_2, show ((2 : ℕ) : ℤ) = 2 from rfl, R2PrimePower.r2_2pow]; rfl
  · rw [R2PrimePowerSplit.r2_1pow p k hp h1, S_prime_pow_1 p k hp h1]; push_cast; ring
  · rw [R2PrimePower.r2_3pow p k hp h3, S_prime_pow_3 p k hp h3]
    by_cases hk : Even k
    · rw [if_pos (Nat.even_iff.1 hk), if_pos hk]; rfl
    · rw [if_neg (fun h => hk (Nat.even_iff.2 h)), if_neg hk]; rfl

/-! ## §3 the assembly -/

/-- ORACLE: spectral-theory/R2Jacobi.v : jacobi_full. `r₂(n) = 4·Sfun n` for `n ≥ 1`, by the
multiplicative-agreement induction of the Rocq file. -/
theorem jacobi_full (n : ℕ) (hn : 1 ≤ n) : (r2 (n : ℤ) : ℤ) = 4 * Sfun n := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  rcases Nat.eq_or_lt_of_le hn with h1 | hn2
  · subst h1; decide +kernel
  obtain ⟨p, hp, hpn⟩ := nat_prime_divisor n hn2
  obtain ⟨v, m', hdec, hpm, hm'1⟩ := nat_padic p hp n hn
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; rw [pow_zero, one_mul] at hdec; exact absurd (hdec ▸ hpn) hpm
    · exact h
  have hcop : Nat.gcd (p ^ v) m' = 1 :=
    gcd_pow_coprime v p m' ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hpv2 : 2 ≤ p ^ v := (Nat.one_lt_pow (by omega) hp.one_lt)
  have hm'lt : m' < n := by
    rw [hdec]; exact lt_mul_left (by omega) (by omega)
  have hmul := R2Multiplicative.r2_mult (p ^ v) m' hcop (by omega) hm'1
  have HA : (r2 ((p ^ v : ℕ) : ℤ) : ℤ) = 4 * Sfun (p ^ v) := by
    rw [Nat.cast_pow]; exact r2_ppow_eq_4S p v hp
  have HB := IH m' hm'lt hm'1
  have HS : Sfun n = Sfun (p ^ v) * Sfun m' := by
    rw [hdec]; exact S_mult _ _ hcop (by omega) hm'1
  have hZ : ((r2 ((p ^ v : ℕ) : ℤ) : ℤ)) * (r2 (m' : ℤ) : ℤ) = 4 * (r2 (n : ℤ) : ℤ) := by
    rw [hdec]; push_cast at hmul ⊢; exact_mod_cast hmul
  rw [HA, HB] at hZ
  rw [HS]
  linarith

/-! ## §4 the master statement -/

/-- ORACLE: spectral-theory/R2Jacobi.v : jacobi_two_squares.
**Jacobi's two-squares formula** `r₂(n) = 4(d₁(n) − d₃(n))`, `n ≥ 1`. -/
theorem jacobi_two_squares (n : ℕ) (hn : 1 ≤ n) :
    (r2 (n : ℤ) : ℤ) = 4 * ((d1 n : ℤ) - (d3 n : ℤ)) := by
  rw [jacobi_full n hn, S_as_d1d3]

/-- The mathlib form (wave 10's statement), derived from this file's route:
`#{(a, b) ∈ ℤ² : a² + b² = n} = 4 Σ_{d∣n} χ₄(d)`. -/
theorem jacobi_two_squares_card (n : ℕ) (hn : 1 ≤ n) :
    (Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = n} : ℤ) =
      4 * ∑ d ∈ n.divisors, (ZMod.χ₄ (d : ZMod 4) : ℤ) := by
  rw [← R2Count.r2_eq_card, jacobi_full n hn, JacobiRHS.Sfun_eq_sum]

end TDLean.Spectral.R2Jacobi
