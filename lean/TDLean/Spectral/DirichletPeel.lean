/-
  TDLean.Spectral.DirichletPeel

  ORACLE: spectral-theory/DirichletPeel.v

  WHAT IS PROVED. Prime-power peeling over `ℕ`: every `n ≥ 2` is `p^v · m` with `p` prime,
  `v ≥ 1`, `p ∤ m`, `1 ≤ m < n` (`nat_ppow_peel`); hence the induction principle "prove
  `P 1` and `P m → P (p^v · m)` for `p` prime, `p ∤ m`" reaches every `n ≥ 1`
  (`mult_ind`). Also the cast `dvd_nat_Z`. All 3 Rocq results are ported.

  TRANSCRIPTION. Rocq's `prime (Z.of_nat p)` ↦ `PrimeFactorizationN.ZPrime (p : ℤ)`
  (`zprime_natCast_iff`: it is `Nat.Prime p`); `Nat.divide` ↦ `∣`.

  MATHLIB IDENTIFICATIONS. The peeling is `Nat.exists_eq_pow_mul_and_not_dvd` at
  `p = Nat.minFac n` (with `v = n.factorization p`, `m = n / p^v`: `ordCompl`). Graph edge:
  `mult_ind` gives the "multiplicative functions are determined by prime powers" principle,
  proved here from `mult_ind` (`multiplicative_eq_of_prime_powers`), which is mathlib's
  `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`.

  FINDINGS. All true and correctly stated. Rocq "Closed under the global context"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeFactorizationExists
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TDLean.Spectral.DirichletPeel

open TDLean.Spectral.PrimeFactorizationN

/-- Rocq's `prime (Z.of_nat p)` is `Nat.Prime p`. -/
theorem zprime_natCast_iff (p : ℕ) : ZPrime (p : ℤ) ↔ p.Prime := by
  constructor
  · rintro ⟨h, -⟩; exact Nat.prime_iff_prime_int.mpr h
  · intro h; exact ⟨Nat.prime_iff_prime_int.mp h, by exact_mod_cast h.pos⟩

/-- ORACLE: spectral-theory/DirichletPeel.v : dvd_nat_Z.
Divisibility in `ℕ` survives the cast to `ℤ`. -/
theorem dvd_nat_Z (x y : ℕ) (h : x ∣ y) : (x : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr h

/-- ORACLE: spectral-theory/DirichletPeel.v : nat_ppow_peel.
Every `n ≥ 2` is `p^v · m` with `p` prime, `p ∤ m`, `v ≥ 1`, `1 ≤ m < n`. -/
theorem nat_ppow_peel (n : ℕ) (hn : 2 ≤ n) : ∃ p v m : ℕ,
    ZPrime (p : ℤ) ∧ n = p ^ v * m ∧ ¬ p ∣ m ∧ 1 ≤ v ∧ 1 ≤ m ∧ m < n := by
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  obtain ⟨v, m, hnd, heq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) (Nat.minFac n) hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at heq; omega
  have hv : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · rw [pow_zero, one_mul] at heq; exact absurd (heq ▸ Nat.minFac_dvd n) hnd
    · exact h
  have hpv : 2 ≤ Nat.minFac n ^ v :=
    le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hv)
  refine ⟨Nat.minFac n, v, m, (zprime_natCast_iff _).mpr hp, heq, hnd, hv, by omega, ?_⟩
  rw [heq]; nlinarith [Nat.pos_of_ne_zero hm0]

/-- ORACLE: spectral-theory/DirichletPeel.v : mult_ind.
To prove `P n` for all `n ≥ 1`, prove `P 1` and `P m → P (p^v · m)` (`p` prime, `p ∤ m`,
`v ≥ 1`, `m ≥ 1`). -/
theorem mult_ind (P : ℕ → Prop) (P1 : P 1)
    (Pstep : ∀ p v m : ℕ, ZPrime (p : ℤ) → ¬ p ∣ m → 1 ≤ v → 1 ≤ m → P m → P (p ^ v * m)) :
    ∀ n, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact P1
    · obtain ⟨p, v, m, hp, heq, hnd, hv, hm, hmn⟩ := nat_ppow_peel n h
      rw [heq]; exact Pstep p v m hp hnd hv hm (IH m hmn hm)

open ArithmeticFunction in
/-- Graph edge: from `mult_ind`, two multiplicative arithmetic functions agreeing on prime
powers `p^v`, `v ≥ 1`, are equal (mathlib: `IsMultiplicative.eq_iff_eq_on_prime_powers`). -/
theorem multiplicative_eq_of_prime_powers {R : Type*} [CommMonoidWithZero R]
    (f g : ArithmeticFunction R) (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) = g (p ^ v)) : f = g := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine mult_ind (fun n => f n = g n) (show f 1 = g 1 by rw [hf.map_one, hg.map_one]) ?_ n hn
  intro p v m hp hnd hv hm ih
  have hp' := (zprime_natCast_iff p).mp hp
  have hcop : Nat.Coprime (p ^ v) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp').mpr hnd)
  rw [hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop, ih, h p v hp' hv]

end TDLean.Spectral.DirichletPeel
