/-
  TDLean.NumberTheory.DiagonalPrimalityConjecture

  ORACLE: number-theory/diagonal_primality_conjecture.v

  WHAT IS PROVED. Despite the name, the file contains no conjecture: every statement is a
  closed theorem about residues modulo 2, 3 and 6:

  * `units_mod6` : for `r < 6`, `r` has an inverse mod 6 iff `r ∈ {1, 5}`;
  * `fermat_mod6` : `n ≥ 1 → (2^(2^n) + 1) % 6 = 5`, `fermat_base_mod6` : `2^(2^n) % 6 = 4`;
  * `mersenne_mod6` : `p ≥ 3 → p odd → (2^p - 1) % 6 = 1` (no primality hypothesis);
  * `prime_gt3_mod6` : every prime `p > 3` has `p % 6 ∈ {1, 5}`;
  * a handful of closed numerical identities (`5 * 5 % 6 = 1`, `(5 + 1) % 6 = 0`, ...).

  MATHLIB IDENTIFICATIONS.
  * Coq `divides d n` is definitionally `d ∣ n`; Coq `is_prime` is `Nat.Prime`
    (`is_prime_iff`).
  * `crt6_unique`/`crt6_compute` are the injectivity of
    `ZMod.chineseRemainder : ZMod 6 ≃+* ZMod 2 × ZMod 3` (`diagonal_crt`).
  * `units_mod6` is `IsUnit (r : ZMod 6) ↔ r ∈ {1, 5}` and `Nat.Coprime r 6 ↔ r ∈ {1, 5}`
    (`units_mod6_isUnit`, `units_mod6_coprime`), i.e. `(ZMod 6)ˣ = {1, -1}`.
  * `prime_gt3_mod6` is `Nat.Coprime p 6` for primes `p > 3` (`prime_gt3_coprime_6`).
  * Honest form of the "complement": `(Fₙ : ZMod 6) = -1`, `(Mₚ : ZMod 6) = 1`, so
    `Fₙ + Mₚ ≡ 0 (mod 6)` (`fermat_mersenne_sum_zero`).

  FINDINGS.
  1. Everything about Fermat/Mersenne numbers holds for *all* `Fₙ` (n ≥ 1) and *all* `Mₚ`
     (p odd ≥ 3), prime or not; primality of `Fₙ`, `Mₚ`, `p` is never assumed or used.
  2. `diagonal_unique` has redundant hypotheses: `r % 3 ≠ 0` follows from `r % 3 = 2`.
     The honest content is `r < 6 → r odd → r % 3 = 2 → r = 5` (`diagonal_unique'`).
  3. `diagonal_complement`, `diagonal_is_neg1`, `diagonal_self_inv`,
     `field_plane_factorizes`, `axes_orthogonal` and refined item 8 are closed numerical
     identities (`rfl`); item 8 "Fermat + Mersenne = 0 mod 6" in `refined_diagonal_conjecture`
     is literally `(5 + 1) % 6 = 0`, not a statement about `Fₙ`, `Mₚ` (that is
     `fermat_mersenne_sum_zero`, which is not in the packaged theorem).
  4. `fermat_odd` holds for all `n` including `n = 0` (`F₀ = 3`).
  5. `refined_diagonal_conjecture` is a conjunction of the above theorems; nothing open.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.DiagonalPrimalityConjecture

/-! ## Section 0 — infrastructure -/

/-- ORACLE: diagonal_primality_conjecture.v : divides (definitionally `d ∣ n`). -/
def divides (d n : ℕ) : Prop := ∃ k, n = d * k

/-- ORACLE: diagonal_primality_conjecture.v : is_prime. -/
def is_prime (p : ℕ) : Prop :=
  p ≥ 2 ∧ ∀ d, divides d p → d = 1 ∨ d = p

/-- Coq's `is_prime` is mathlib's `Nat.Prime`. -/
theorem is_prime_iff (p : ℕ) : is_prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]; rfl

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : crt2. -/
theorem crt2 (n : ℕ) : n % 2 = (n % 6) % 2 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : crt3. -/
theorem crt3 (n : ℕ) : n % 3 = (n % 6) % 3 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : crt6_unique. -/
theorem crt6_unique (r s : ℕ) (hr : r < 6) (hs : s < 6)
    (h2 : r % 2 = s % 2) (h3 : r % 3 = s % 3) : r = s := by
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : crt6_compute. -/
theorem crt6_compute (x r : ℕ) (hr : r < 6)
    (h2 : x % 2 = r % 2) (h3 : x % 3 = r % 3) : x % 6 = r := by
  omega

/-- The CRT lemmas are mathlib's `ZMod.chineseRemainder` for `6 = 2 * 3`. -/
theorem diagonal_crt (x : ℕ) :
    ZMod.chineseRemainder (m := 2) (n := 3) (by decide) (x : ZMod 6) =
      ((x : ZMod 2), (x : ZMod 3)) := by
  rw [map_natCast]; ext <;> simp

/-! ## Section 1 — the orthogonal axes -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : axes_orthogonal. -/
theorem axes_orthogonal : Nat.gcd 2 3 = 1 := rfl

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : field_plane_factorizes. -/
theorem field_plane_factorizes : (6 : ℕ) = 2 * 3 := rfl

/-! ## Section 2 — units -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : units_mod6. -/
theorem units_mod6 (r : ℕ) (hr : r < 6) :
    (∃ s, s < 6 ∧ (r * s) % 6 = 1) ↔ (r = 1 ∨ r = 5) := by
  constructor
  · rintro ⟨s, hs, h⟩
    interval_cases r <;> interval_cases s <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩

/-- `units_mod6` in mathlib terms: the units of `ZMod 6` are `1` and `5 = -1`. -/
theorem units_mod6_isUnit (r : ℕ) (hr : r < 6) :
    IsUnit (r : ZMod 6) ↔ (r = 1 ∨ r = 5) := by
  rw [ZModChoiceFree.isUnit_iff_coprime]
  revert r; decide

/-- `units_mod6` via coprimality. -/
theorem units_mod6_coprime (r : ℕ) (hr : r < 6) : Nat.Coprime r 6 ↔ (r = 1 ∨ r = 5) := by
  interval_cases r <;> decide

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : diagonal_is_neg1.
  A closed numerical identity. -/
theorem diagonal_is_neg1 : (5 + 1) % 6 = 0 := rfl

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : diagonal_self_inv.
  A closed numerical identity. -/
theorem diagonal_self_inv : (5 * 5) % 6 = 1 := rfl

/-! ## Section 3 — powers of 2 modulo 3 -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : pow2_mod3_even. -/
theorem pow2_mod3_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, (by decide : 2 ^ 2 % 3 = 1), Nat.one_pow]

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : pow2_mod3_odd. -/
theorem pow2_mod3_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow2_mod3_even]

/-! ## Section 4 — Fermat numbers -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : pow2_even. -/
theorem pow2_even (n : ℕ) (hn : n ≥ 1) : ∃ k, 2 ^ n = 2 * k :=
  ⟨2 ^ (n - 1), by rw [← pow_succ']; congr 1; omega⟩

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : two_pow_ge1. -/
theorem two_pow_ge1 (n : ℕ) : 2 ^ n ≥ 1 := Nat.one_le_two_pow

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : pow2_pow2_even. -/
theorem pow2_pow2_even (n : ℕ) : ∃ k, 2 ^ (2 ^ n) = 2 * k :=
  pow2_even _ (two_pow_ge1 n)

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_odd.
  Holds for every `n`, including `n = 0`. -/
theorem fermat_odd (n : ℕ) : (2 ^ (2 ^ n) + 1) % 2 = 1 := by
  obtain ⟨k, hk⟩ := pow2_pow2_even n
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_mod3. -/
theorem fermat_mod3 (n : ℕ) (hn : n ≥ 1) : (2 ^ (2 ^ n) + 1) % 3 = 2 := by
  obtain ⟨k, hk⟩ := pow2_even n hn
  have := pow2_mod3_even k
  rw [hk]; omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_base_mod6. -/
theorem fermat_base_mod6 (n : ℕ) (hn : n ≥ 1) : 2 ^ (2 ^ n) % 6 = 4 := by
  have h2 := fermat_odd n
  have h3 := fermat_mod3 n hn
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_mod6.
  Every Fermat number `Fₙ`, `n ≥ 1` (prime or not), is `≡ 5 ≡ -1 (mod 6)`. -/
theorem fermat_mod6 (n : ℕ) (hn : n ≥ 1) : (2 ^ (2 ^ n) + 1) % 6 = 5 := by
  have h2 := fermat_odd n
  have h3 := fermat_mod3 n hn
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_on_diagonal. -/
theorem fermat_on_diagonal (n : ℕ) (hn : n ≥ 1) :
    ((2 ^ (2 ^ n) + 1) % 2, (2 ^ (2 ^ n) + 1) % 3) = (1, 2) := by
  rw [fermat_odd, fermat_mod3 n hn]

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_step. -/
theorem fermat_step (n : ℕ) (hn : n ≥ 1) : (2 ^ (2 ^ n) + 1) % 6 = (4 + 1) % 6 :=
  fermat_mod6 n hn

/-- Mathlib form: `Fₙ = -1` in `ZMod 6` for `n ≥ 1`. -/
theorem fermat_zmod6 (n : ℕ) (hn : n ≥ 1) : ((2 ^ (2 ^ n) + 1 : ℕ) : ZMod 6) = -1 := by
  rw [← ZMod.natCast_mod, fermat_mod6 n hn]; decide

/-! ## Section 5 — Mersenne numbers -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : pow2_ge2. -/
theorem pow2_ge2 (p : ℕ) (hp : p ≥ 1) : 2 ^ p ≥ 2 := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : sub1_mod3. -/
theorem sub1_mod3 (x : ℕ) (hx : x ≥ 2) (h : x % 3 = 2) : (x - 1) % 3 = 1 := by
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : mersenne_odd. -/
theorem mersenne_odd (p : ℕ) (hp : p ≥ 1) : (2 ^ p - 1) % 2 = 1 := by
  obtain ⟨k, hk⟩ := pow2_even p hp
  have := pow2_ge2 p hp
  omega

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : mersenne_mod6.
  Only `p` odd, `p ≥ 3` is assumed (no primality of `p` or of `Mₚ`). -/
theorem mersenne_mod6 (p : ℕ) (hp : p ≥ 3) (hodd : p % 2 = 1) : (2 ^ p - 1) % 6 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have h2 := mersenne_odd (2 * k + 1) (by omega)
  have h3 := pow2_mod3_odd k
  have h8 := pow2_ge2 (2 * k + 1) (by omega)
  omega

/-! ## Section 6 — the complement relationship -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : diagonal_complement.
  A closed numerical identity. -/
theorem diagonal_complement : (5 + 1) % 6 = 0 ∧ (1 + 5) % 6 = 0 := ⟨rfl, rfl⟩

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : fermat_mersenne_sum_zero.
  I.e. `Fₙ + Mₚ ≡ 0 (mod 6)` for every `n ≥ 1` and odd `p ≥ 3`. -/
theorem fermat_mersenne_sum_zero (n p : ℕ) (hn : n ≥ 1) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    ((2 ^ (2 ^ n) + 1) % 6 + (2 ^ p - 1) % 6) % 6 = 0 := by
  rw [fermat_mod6 n hn, mersenne_mod6 p hp hodd]

/-! ## Section 7 — primes off the axes -/

/-- Mathlib form: a prime `p > 3` is coprime to 6. -/
theorem prime_gt3_coprime_6 (p : ℕ) (hp : p.Prime) (h : p > 3) : Nat.Coprime p 6 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_primes hp Nat.prime_two).2 (by omega),
    (Nat.coprime_primes hp Nat.prime_three).2 (by omega)⟩

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : prime_gt3_mod6. -/
theorem prime_gt3_mod6 (p : ℕ) (hp : is_prime p) (h : p > 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hc := prime_gt3_coprime_6 p ((is_prime_iff p).1 hp) h
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hc
  have : p % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases hr : p % 6 <;> simp_all

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : diagonal_unique.
  The hypothesis `r % 3 ≠ 0` is implied by `r % 3 = 2`; see `diagonal_unique'`. -/
theorem diagonal_unique (r : ℕ) (hr : r < 6) (h2 : r % 2 ≠ 0) (_h3 : r % 3 ≠ 0)
    (hm : r % 3 = 2) : r = 5 := by
  omega

/-- `diagonal_unique` without its redundant hypothesis. -/
theorem diagonal_unique' (r : ℕ) (hr : r < 6) (h2 : r % 2 ≠ 0) (hm : r % 3 = 2) : r = 5 := by
  omega

/-! ## Section 8 — the packaged statement -/

/-- ORACLE: number-theory/diagonal_primality_conjecture.v : refined_diagonal_conjecture.
  A conjunction of the theorems above; nothing in it is conjectural. Item 8 is the closed
  identity `(5 + 1) % 6 = 0`. -/
theorem refined_diagonal_conjecture :
    Nat.gcd 2 3 = 1 ∧
    (6 : ℕ) = 2 * 3 ∧
    (∀ r, r < 6 → ((∃ s, s < 6 ∧ (r * s) % 6 = 1) ↔ (r = 1 ∨ r = 5))) ∧
    (5 * 5) % 6 = 1 ∧
    (∀ n, n ≥ 1 → (2 ^ (2 ^ n) + 1) % 6 = 5) ∧
    (∀ n, n ≥ 1 → 2 ^ (2 ^ n) % 6 = 4) ∧
    (∀ p, p ≥ 3 → p % 2 = 1 → (2 ^ p - 1) % 6 = 1) ∧
    (5 + 1) % 6 = 0 ∧
    (∀ p, is_prime p → p > 3 → p % 6 = 1 ∨ p % 6 = 5) ∧
    (∀ r, r < 6 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 3 = 2 → r = 5) :=
  ⟨axes_orthogonal, field_plane_factorizes, units_mod6, diagonal_self_inv, fermat_mod6,
    fermat_base_mod6, mersenne_mod6, rfl, prime_gt3_mod6, diagonal_unique⟩

end TDLean.NumberTheory.DiagonalPrimalityConjecture
