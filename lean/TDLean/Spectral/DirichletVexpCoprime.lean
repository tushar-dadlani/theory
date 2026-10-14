/-
  TDLean.Spectral.DirichletVexpCoprime

  ORACLE: spectral-theory/DirichletVexpCoprime.v

  WHAT THE ROCQ FILE PROVES. For DirichletVonMangoldt's computable `vexp` (base prime of a
  prime power, else `1`): `vexp (a·b) = 1` whenever `gcd a b = 1` and `a, b ≥ 2`
  (`vexp_coprime`). Ingredients: the cast `(x : ℤ) ∣ (y : ℤ) → x ∣ y` (`dvd_Z_nat`); `find`
  on an increasing `seq` returns the least hit (`find_seq_least`), so `least_factor n` is
  `≥ 2` and below every divisor `≥ 2` (`least_factor_ge2`, `least_factor_min`); `strip`
  reaching `1` means `n` is a power of `q` (`strip_reverse`); a prime dividing a product or a
  power divides a factor or the base (`prime_dvd_mult_nat`, `prime_dvd_pow`); every `a ≥ 2`
  has a prime factor (`prime_factor_ex`).

  TRANSCRIPTION. Rocq's `prime (Z.of_nat r)` ↦ `PrimeFactorizationN.ZPrime (r : ℤ)`, which is
  `Nat.Prime r` (`DirichletPeel.zprime_natCast_iff`); `Nat.divide` ↦ `∣`; `find g (seq a len)`
  ↦ `(List.range' a len).find? g`.

  MATHLIB IDENTIFICATIONS. `least_factor_min` is `Nat.minFac_le_of_dvd` through
  `DirichletVonMangoldt.least_factor_eq_minFac`; `prime_dvd_pow` is `Nat.Prime.dvd_of_dvd_pow`;
  `prime_factor_ex` is `Nat.exists_prime_and_dvd`; `vexp_coprime` follows from
  `vexp_eq` (`vexp n = minFac n` on prime powers, else `1`) and the fact that a product of two
  coprime factors `≥ 2` is not a prime power (`not_isPrimePow_mul_of_coprime`, from
  `Nat.Coprime.isPrimePow_dvd_mul`). With `DirichletVonMangoldt.vexp_eq_exp_vonMangoldt` this is
  `Λ (a·b) = 0` (`vonMangoldt_mul_coprime`).

  FINDINGS. All true as stated. `strip_reverse` holds for every fuel (no relation between
  fuel and `n` is needed: running out of fuel returns `n` itself, so `n = 1 = q⁰`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]` at most.
-/
import TDLean.Spectral.DirichletVonMangoldt
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.PrimeFactorizationExists
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.Basic

namespace TDLean.Spectral.DirichletVexpCoprime

open TDLean.Spectral.DirichletVonMangoldt TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.DirichletPeel

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : dvd_Z_nat. (mathlib:
`Int.natCast_dvd_natCast`.) -/
theorem dvd_Z_nat (x y : ℕ) (h : (x : ℤ) ∣ (y : ℤ)) : x ∣ y := Int.natCast_dvd_natCast.mp h

/-! ## `find` on an increasing range returns the least hit -/

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : find_seq_least. -/
theorem find_seq_least (len a : ℕ) (g : ℕ → Bool) (x : ℕ)
    (hf : (List.range' a len).find? g = some x) (y : ℕ) (hy : y ∈ List.range' a len)
    (hgy : g y = true) : x ≤ y := by
  induction len generalizing a with
  | zero => simp at hy
  | succ len ih =>
    rw [List.range'_succ] at hf hy
    rw [List.find?_cons] at hf
    cases hga : g a with
    | true =>
      rw [hga] at hf
      cases hf
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · rw [List.mem_range'_1] at hy; omega
    | false =>
      rw [hga] at hf
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hga] at hgy; cases hgy
      · exact ih (a + 1) hf hy

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : least_factor_min. -/
theorem least_factor_min (n e : ℕ) (hn : 2 ≤ n) (he : 2 ≤ e) (hd : e ∣ n) :
    least_factor n ≤ e := by
  rw [least_factor_eq_minFac n hn]
  exact Nat.minFac_le_of_dvd he hd

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : least_factor_ge2. -/
theorem least_factor_ge2 (n : ℕ) (hn : 2 ≤ n) : 2 ≤ least_factor n := by
  rw [least_factor_eq_minFac n hn]
  exact (Nat.minFac_prime (by omega)).two_le

/-! ## `strip` reversed -/

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : strip_reverse. Any fuel. -/
theorem strip_reverse (fuel n q : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hs : strip fuel n q = 1) :
    ∃ k, n = q ^ k := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [strip] using hs⟩
  | succ f ih =>
    simp only [strip] at hs
    split_ifs at hs with hmod
    · have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hq1 : 1 ≤ n / q :=
        (Nat.one_le_div_iff (by omega)).2 (Nat.le_of_dvd (by omega) hdvd)
      obtain ⟨k, hk⟩ := ih (n / q) hq1 hs
      exact ⟨k + 1, by rw [pow_succ, ← hk, Nat.div_mul_cancel hdvd]⟩
    · exact ⟨0, by simpa using hs⟩

/-! ## primes dividing products and powers -/

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : prime_dvd_mult_nat. -/
theorem prime_dvd_mult_nat (r a b : ℕ) (hr : ZPrime (r : ℤ)) (hd : r ∣ a * b) :
    r ∣ a ∨ r ∣ b :=
  ((zprime_natCast_iff r).1 hr).dvd_mul.1 hd

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : prime_dvd_pow. (mathlib:
`Nat.Prime.dvd_of_dvd_pow`.) -/
theorem prime_dvd_pow (r a k : ℕ) (hr : ZPrime (r : ℤ)) (hd : r ∣ a ^ k) : r ∣ a :=
  ((zprime_natCast_iff r).1 hr).dvd_of_dvd_pow hd

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : prime_factor_ex. (mathlib:
`Nat.exists_prime_and_dvd`.) -/
theorem prime_factor_ex (a : ℕ) (ha : 2 ≤ a) : ∃ r : ℕ, ZPrime (r : ℤ) ∧ r ∣ a ∧ 2 ≤ r := by
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  exact ⟨r, (zprime_natCast_iff r).2 hr, hra, hr.two_le⟩

/-! ## `vexp (a·b) = 1` -/

/-- A product of two coprime factors `≥ 2` is not a prime power. -/
theorem not_isPrimePow_mul_of_coprime (a b : ℕ) (hco : Nat.gcd a b = 1) (ha : 2 ≤ a)
    (hb : 2 ≤ b) : ¬ IsPrimePow (a * b) := by
  intro h
  rcases (Nat.Coprime.isPrimePow_dvd_mul hco h).1 dvd_rfl with h' | h'
  · have := Nat.le_of_dvd (by omega) h'; nlinarith
  · have := Nat.le_of_dvd (by omega) h'; nlinarith

/-- ORACLE: spectral-theory/DirichletVexpCoprime.v : vexp_coprime. -/
theorem vexp_coprime (a b : ℕ) (hco : Nat.gcd a b = 1) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    vexp (a * b) = 1 := by
  rw [vexp_eq, if_neg (not_isPrimePow_mul_of_coprime a b hco ha hb)]

/-- With `vexp = exp ∘ Λ`: `Λ (a·b) = 0` for coprime `a, b ≥ 2` (mathlib's `vonMangoldt`). -/
theorem vonMangoldt_mul_coprime (a b : ℕ) (hco : Nat.gcd a b = 1) (ha : 2 ≤ a)
    (hb : 2 ≤ b) : ArithmeticFunction.vonMangoldt (a * b) = 0 :=
  ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (not_isPrimePow_mul_of_coprime a b hco ha hb)

end TDLean.Spectral.DirichletVexpCoprime
