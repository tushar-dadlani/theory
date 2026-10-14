/-
  TDLean.Spectral.CEisensteinInert

  ORACLE: spectral-theory/CEisensteinInert.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`): squares are `0` or `1` mod 3
  (`sq_mod3`); the norm `N = a² − ab + b²` is `0` or `1` mod 3 (`enorm_mod3`, from
  `4N = (2a − b)² + 3b²`), so no element has norm `≡ 2 (mod 3)` (`no_norm_2mod3`); and a
  rational prime `p ≡ 2 (mod 3)` is irreducible in `ℤ[ω]` (`eisenstein_inert`).

  Transcription. Rocq `prime (Z.of_nat p)` is `p.Prime` (`Nat.prime_iff_prime_int`);
  `Z.modulo` is `%` on `ℤ` (Euclidean for modulus 3).

  mathlib identifications (through `CEisenstein.toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `eirred ↔ Irreducible ↔ Prime` (`CEisensteinGcd.eirred_iff_prime`, `ℤ[ω]` a UFD by
    `CEisensteinDiv.instEuclideanDomain`), so `eisenstein_inert` says `(p : ℤ[ω])` is a prime
    element of mathlib's quadratic algebra (`prime_of_mod_three_eq_two`).
  * `enorm_mod3` is about mathlib's `QuadraticAlgebra.norm` (`norm_mod_three`).
  * Beyond Rocq: `3` ramifies, `3 = −ω²(1 − ω)²` (`three_eq`) with `1 − ω` prime of norm 3
    (`one_sub_omega_prime`). The converse of `eisenstein_inert` (`p` prime in `ℤ[ω]` iff
    `p ≡ 2 mod 3`) is `CEisensteinSplit.prime_natCast_iff`.

  Findings. All true as stated; `no_norm_2mod3` is pure congruence, as the header says.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinGcd

namespace TDLean.Spectral.CEisensteinInert

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinUnits
  TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd

/-! ## A. squares mod 3 -/

/-- ORACLE: spectral-theory/CEisensteinInert.v : sq_mod3. -/
theorem sq_mod3 (s : ℤ) : s * s % 3 = 0 ∨ s * s % 3 = 1 := by
  rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with h | h | h <;>
    simp [Int.mul_emod, h]

/-! ## B. the norm is never 2 mod 3 -/

/-- ORACLE: spectral-theory/CEisensteinInert.v : enorm_mod3. -/
theorem enorm_mod3 (z : Eis) : enorm z % 3 = 0 ∨ enorm z % 3 = 1 := by
  have h4 := enorm_four z
  set s := 2 * z.ea - z.eb
  have hc : enorm z % 3 = s * s % 3 := by
    have : enorm z - s * s = 3 * (z.eb * z.eb - enorm z) := by linarith
    omega
  rw [hc]; exact sq_mod3 s

/-- ORACLE: spectral-theory/CEisensteinInert.v : no_norm_2mod3. -/
theorem no_norm_2mod3 (m : ℤ) (hm : m % 3 = 2) (z : Eis) : enorm z ≠ m := by
  intro h; rcases enorm_mod3 z with H | H <;> omega

/-- `enorm_mod3` for mathlib's norm on `QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem norm_mod_three (x : EisQA) :
    QuadraticAlgebra.norm x % 3 = 0 ∨ QuadraticAlgebra.norm x % 3 = 1 := by
  rw [show x = toQA (toQA.symm x) by simp, ← enorm_eq_norm]; exact enorm_mod3 _

/-! ## C. such a prime is irreducible -/

/-- A divisor-norm dichotomy: if `N d · N q = p²` with `p` prime then one of the norms is
`1`, or `N d = p`, or `N q = p`. -/
theorem norm_cases (P a b : ℤ) (hP : Prime P) (hP0 : 0 < P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * b = P * P) : a = 1 ∨ b = 1 ∨ a = P ∨ b = P := by
  have hPn : (P.natAbs).Prime := Int.prime_iff_natAbs_prime.1 hP
  have hab : a.natAbs * b.natAbs = P.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, h, Int.natAbs_mul, sq]
  have hd : a.natAbs ∣ P.natAbs ^ 2 := ⟨_, hab.symm⟩
  rw [Nat.dvd_prime_pow hPn] at hd
  obtain ⟨i, hi, hai⟩ := hd
  have hP1 := hPn.one_lt
  interval_cases i
  · left; simp at hai; omega
  · right; right; left; simp at hai; omega
  · right; left
    rw [hai] at hab
    have : b.natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity) (hab.trans (mul_one _).symm)
    omega

/-- ORACLE: spectral-theory/CEisensteinInert.v : eisenstein_inert.
A rational prime `p ≡ 2 (mod 3)` is irreducible in `ℤ[ω]`. -/
theorem eisenstein_inert (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2) :
    eirred ⟨(p : ℤ), 0⟩ := by
  set P : ℤ := (p : ℤ)
  have hP2 : 2 ≤ P := by have := hp.two_le; omega
  have hPm : P % 3 = 2 := by omega
  have hPpr : Prime P := Nat.prime_iff_prime_int.1 hp
  have hPe : CEisenstein.enorm (⟨P, 0⟩ : Eis) = P * P := by simp [CEisenstein.enorm]
  refine ⟨fun hu => ?_, fun h => ?_, fun d q hdq => ?_⟩
  · have := eunit_norm _ hu; rw [hPe] at this; nlinarith
  · have := congrArg Eis.ea h; simp [ezero] at this; omega
  · have hn : enorm d * enorm q = P * P := by rw [← hPe, hdq, enorm_mul]
    rcases norm_cases P _ _ hPpr (by omega) (enorm_nonneg d) (enorm_nonneg q) hn with
      h | h | h | h
    · exact Or.inl (norm_eunit _ h)
    · exact Or.inr (norm_eunit _ h)
    · exact absurd h (no_norm_2mod3 P hPm d)
    · exact absurd h (no_norm_2mod3 P hPm q)

/-- `eisenstein_inert` in mathlib's language: `p ≡ 2 (mod 3)` is a prime element of
`ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem prime_of_mod_three_eq_two (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2) :
    Prime (p : EisQA) := by
  have := (eirred_iff_prime _).1 (eisenstein_inert p hp hm)
  convert this using 1

/-! ## The ramified prime 3 -/

/-- `3 = −ω²(1 − ω)²` in `ℤ[ω]`. -/
theorem three_eq :
    (3 : EisQA) = -(QuadraticAlgebra.omega ^ 2 * (1 - QuadraticAlgebra.omega) ^ 2) := by
  ext <;> simp [pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- `1 − ω` has norm `3`, hence is prime in `ℤ[ω]`. -/
theorem one_sub_omega_prime : Prime (1 - QuadraticAlgebra.omega : EisQA) := by
  have hirr := irreducible_of_norm_prime (1 - QuadraticAlgebra.omega : EisQA)
    (by rw [show QuadraticAlgebra.norm (1 - QuadraticAlgebra.omega : EisQA) = 3 by
          simp [QuadraticAlgebra.norm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]]
        exact Int.prime_three)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr

end TDLean.Spectral.CEisensteinInert
