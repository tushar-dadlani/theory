/-
  TDLean.Spectral.DirichletMod4

  ORACLE: spectral-theory/DirichletMod4.v

  WHAT IS PROVED. One theorem, `dirichlet_1_mod_4`: for every `m` there is a prime `q > m`
  with `q ≡ 1 (mod 4)` — the case `n = 4` of Dirichlet's theorem, for the residue class `1`
  only (nothing about primes `≡ 3 (mod 4)`). Proof (Rocq's, ported step by step): `a = 2·m!`,
  `q` a prime factor of `a² + 1`; then `q ∤ a` (so `q > m`), `q ≠ 2`, `q ∣ a⁴ − 1`,
  `q ∤ a² − 1`, `q ∤ a − 1`, so by the order lemma (`OrderPrimeMod.order_prime_mod`) the order
  of `a` mod `q` is `4` and `4 ∣ q − 1`.

  TRANSCRIPTION. Rocq `prime (Z.of_nat q)` is `q.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `fact` is `Nat.factorial`; `Nat.divide` is `∣`; `-` is truncated subtraction in both.

  MATHLIB IDENTIFICATIONS. The statement is mathlib's `Nat.exists_prime_gt_modEq_one` at
  `k = 4` (`Mathlib.NumberTheory.PrimesCongruentOne`, cyclotomic polynomials; not in the
  banned `LSeries` tree) — `dirichlet_1_mod_4_mathlib` re-derives it from there. As a set:
  `{q | q.Prime ∧ q % 4 = 1}` is infinite (`infinite_primes_one_mod_four`, from the Rocq
  proof) and equals mathlib's `{q | q.Prime ∧ q ≡ 1 [MOD 4]}` of
  `Nat.infinite_setOf_prime_modEq_one` (`setOf_eq_modEq`). The step "`q ∣ a² + 1` ⇒
  `q % 4 ≠ 3`" is mathlib's `ZMod.mod_four_ne_three_of_sq_eq_neg_one`
  (`prime_dvd_sq_add_one_mod_four`, an alternative to the order argument).

  FINDINGS. True as stated, not vacuous (`q > m` for every `m`). Rocq "AXIOM-FREE"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EuclidPrimes
import TDLean.Spectral.OrderPrimeMod
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace TDLean.Spectral.DirichletMod4

/-- ORACLE: spectral-theory/DirichletMod4.v : dirichlet_1_mod_4.
For every `m` there is a prime `q > m` with `q ≡ 1 (mod 4)`; Rocq's proof via a prime factor
of `(2·m!)² + 1` and the order lemma. -/
theorem dirichlet_1_mod_4 (m : ℕ) : ∃ q, q.Prime ∧ m < q ∧ q % 4 = 1 := by
  set a := 2 * m.factorial with ha
  have hf := m.factorial_pos
  have ha2 : 2 ≤ a := by omega
  have hasq : 4 ≤ a ^ 2 := by nlinarith
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (n := a ^ 2 + 1) (by omega)
  have hq2 := hq.two_le
  have h2a : 2 ∣ a := ⟨m.factorial, rfl⟩
  -- q ∤ a
  have hqa : ¬ q ∣ a := fun hd => by
    have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_pow hd two_ne_zero)).1 hqN
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  -- q > m
  have hgt : m < q := by
    by_contra hle
    exact hqa ((Nat.dvd_factorial hq.pos (by omega)).mul_left 2)
  -- q ≠ 2
  have hqne2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow h2a two_ne_zero)).1 hqN
    omega
  -- q ∣ a⁴ − 1
  have hq4 : q ∣ a ^ 4 - 1 := by
    have hid : a ^ 4 - 1 = (a ^ 2 + 1) * (a ^ 2 - 1) := by
      have h4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [h4]
      zify [show 1 ≤ a ^ 2 by omega, show 1 ≤ a ^ 2 * a ^ 2 by nlinarith]
      ring
    rw [hid]; exact hqN.mul_right _
  -- q ∤ a² − 1
  have hna2 : ¬ q ∣ a ^ 2 - 1 := fun hd => by
    have h2 : q ∣ 2 := by
      have := Nat.dvd_sub hqN hd
      rwa [show a ^ 2 + 1 - (a ^ 2 - 1) = 2 by omega] at this
    exact hqne2 (le_antisymm (Nat.le_of_dvd two_pos h2) hq2)
  refine ⟨q, hq, hgt, ?_⟩
  have hdvd4 : 4 ∣ q - 1 := by
    refine OrderPrimeMod.order_prime_mod q a 4 hq hqa (by norm_num) hq4 fun d hd hd4 => ?_
    interval_cases d
    · norm_num at hd
    · intro h1
      apply hna2
      have : a - 1 ∣ a ^ 2 - 1 :=
        Dvd.intro (a + 1) (by zify [show 1 ≤ a by omega, show 1 ≤ a ^ 2 by omega]; ring)
      exact (pow_one a ▸ h1).trans this
    · exact hna2
    · norm_num at hd
  omega

/-- `dirichlet_1_mod_4` in the Rocq form, with `prime (Z.of_nat q)`. -/
theorem dirichlet_1_mod_4_zprime (m : ℕ) :
    ∃ q : ℕ, PrimeFactorizationN.ZPrime (q : ℤ) ∧ m < q ∧ q % 4 = 1 := by
  obtain ⟨q, hq, h1, h2⟩ := dirichlet_1_mod_4 m
  exact ⟨q, (EuclidPrimes.zprime_natCast_iff q).2 hq, h1, h2⟩

/-- mathlib's form: `Nat.exists_prime_gt_modEq_one` at `k = 4`. -/
theorem dirichlet_1_mod_4_mathlib (m : ℕ) : ∃ q, q.Prime ∧ m < q ∧ q % 4 = 1 := by
  obtain ⟨q, hq, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 4) m (by norm_num)
  exact ⟨q, hq, hlt, hmod⟩

/-- The Rocq residue condition is mathlib's `ModEq`. -/
theorem setOf_eq_modEq :
    {q : ℕ | q.Prime ∧ q % 4 = 1} = {q : ℕ | q.Prime ∧ q ≡ 1 [MOD 4]} := by
  ext q; simp [Nat.ModEq]

/-- Infinitely many primes `≡ 1 (mod 4)`, from the Rocq proof. -/
theorem infinite_primes_one_mod_four : {q : ℕ | q.Prime ∧ q % 4 = 1}.Infinite :=
  Set.infinite_of_forall_exists_gt fun m => by
    obtain ⟨q, hq, hlt, hmod⟩ := dirichlet_1_mod_4 m
    exact ⟨q, ⟨hq, hmod⟩, hlt⟩

/-- The same set is mathlib's `Nat.infinite_setOf_prime_modEq_one` at `k = 4`. -/
theorem infinite_primes_one_mod_four_mathlib : {q : ℕ | q.Prime ∧ q % 4 = 1}.Infinite := by
  rw [setOf_eq_modEq]; exact Nat.infinite_setOf_prime_modEq_one (by norm_num)

/-- The quadratic-residue route: an odd prime factor of `a² + 1` is not `≡ 3 (mod 4)`
(mathlib `ZMod.mod_four_ne_three_of_sq_eq_neg_one`). -/
theorem prime_dvd_sq_add_one_mod_four {q a : ℕ} (hq : q.Prime) (hd : q ∣ a ^ 2 + 1) :
    q % 4 ≠ 3 := by
  haveI := Fact.mk hq
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (a : ZMod q))
  have : ((a ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at this
  exact eq_neg_of_add_eq_zero_left this

/-- Non-vacuity: at `m = 0` the construction gives `a = 2`, `a² + 1 = 5`, and `5 ≡ 1 (mod 4)`
is a prime above `0`. -/
theorem dirichlet_1_mod_4_example : (5 : ℕ).Prime ∧ 0 < 5 ∧ 5 % 4 = 1 :=
  ⟨by decide, by norm_num, by norm_num⟩

end TDLean.Spectral.DirichletMod4
