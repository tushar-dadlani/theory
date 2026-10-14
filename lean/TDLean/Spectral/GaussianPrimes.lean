/-
  TDLean.Spectral.GaussianPrimes

  ORACLE: spectral-theory/GaussianPrimes.v

  WHAT IS PROVED. How rational primes behave in `ℤ[i]`, on the Rocq Gaussian integers `ZI`.
  All 7 Rocq results ported:
  * `norm_ZI0`: `N(0) = 0`;
  * `norm_prime_irreducible`: if `N(π)` is a rational prime, `π` is irreducible;
  * `two_ramifies`, `two_eq`: `1 + i` is irreducible and `2 = (1 + i)(1 − i)`;
  * `prime1_splits`: a prime `p ≡ 1 (mod 4)` is `p = (a + bi)(a − bi)` with `a + bi`
    irreducible of norm `p` (Fermat, `SumTwoSquaresConverse.sum2_prime1`);
  * `prime3_inert`: a prime `p ≡ 3 (mod 4)` stays irreducible in `ℤ[i]`;
  * `gaussian_prime_classification`: the conjunction of the above.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `Nat.Prime p` (`EuclidPrimes.zprime_natCast_iff`);
  Rocq `prime z` for `z : ℤ` is `PrimeFactorizationN.ZPrime z` (`Prime z ∧ 0 < z`).

  MATHLIB IDENTIFICATIONS (via `GaussianIntegers.toGaussianInt : ZI ≃ ℤ[i]`, under which
  `ZIirreducible` is `Irreducible`, equivalently `Prime`: `GaussianIrreducible`).
  * `norm_prime_irreducible` holds in every `ℤ√d`: `irreducible_of_prime_norm`
    (`Prime z.norm → Irreducible z`, from `Zsqrtd.norm_mul`, `Zsqrtd.isUnit_iff_norm_isUnit`).
  * `prime3_inert` is `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`; the honest
    statement is the equivalence `prime_natCast_iff : Prime (p : ℤ[i]) ↔ p % 4 = 3`.
  * `prime1_splits` uses `Nat.Prime.sq_add_sq`; the complete split criterion is
    `exists_norm_eq_iff : (∃ π : ℤ[i], π.norm = p) ↔ p % 4 ≠ 3`, and then `π` is prime
    (`prime_of_norm_eq`).
  * `2 = (1 + i)(1 − i)` in `ℤ[i]`: `two_eq_gaussianInt`.

  FINDINGS. All 7 true as stated; none vacuous. Rocq closed under the global context; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussianIrreducible
import TDLean.Spectral.TwoSquaresFull
import TDLean.Spectral.EuclidPrimes

namespace TDLean.Spectral.GaussianPrimes

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianIrreducible TDLean.Spectral.SumTwoSquares
open TDLean.Spectral.PrimeFactorizationN (ZPrime)

/-- ORACLE: spectral-theory/GaussianPrimes.v : norm_ZI0. -/
theorem norm_ZI0 : ZInorm (-1) ZI0 = 0 := by simp [ZInorm, ZI0]

/-- In every `ℤ√d`, an element of prime norm is irreducible. -/
theorem irreducible_of_prime_norm {d : ℤ} (z : ℤ√d) (hz : Prime z.norm) : Irreducible z := by
  refine ⟨fun hu => hz.not_unit ((Zsqrtd.isUnit_iff_norm_isUnit z).1 hu), fun a b hab => ?_⟩
  have hn : z.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
  rw [hn] at hz
  rcases hz.irreducible.isUnit_or_isUnit rfl with h | h
  · exact Or.inl ((Zsqrtd.isUnit_iff_norm_isUnit a).2 h)
  · exact Or.inr ((Zsqrtd.isUnit_iff_norm_isUnit b).2 h)

/-- ORACLE: spectral-theory/GaussianPrimes.v : norm_prime_irreducible.
If `N(π)` is a rational prime then `π` is irreducible. -/
theorem norm_prime_irreducible (pi : ZI) (hp : ZPrime (ZInorm (-1) pi)) : ZIirreducible pi := by
  rw [ZIirreducible_iff_irreducible]
  exact irreducible_of_prime_norm _ (by rw [toGaussianInt_norm]; exact hp.1)

/-- ORACLE: spectral-theory/GaussianPrimes.v : two_ramifies. `1 + i` is irreducible. -/
theorem two_ramifies : ZIirreducible ⟨1, 1⟩ :=
  norm_prime_irreducible _ (by
    rw [show ZInorm (-1) ⟨1, 1⟩ = ((2 : ℕ) : ℤ) by simp [ZInorm]]
    exact (EuclidPrimes.zprime_natCast_iff 2).2 Nat.prime_two)

/-- ORACLE: spectral-theory/GaussianPrimes.v : two_eq. `2 = (1 + i)(1 − i)`. -/
theorem two_eq : ZtoZI 2 = ZImul ⟨1, 1⟩ (ZIconj ⟨1, 1⟩) := by
  ext <;> simp [ZtoZI, ZImul, ZImulg, ZIconj]

/-- `two_eq` in `ℤ[i]`. -/
theorem two_eq_gaussianInt : (2 : GaussianInt) = ⟨1, 1⟩ * star ⟨1, 1⟩ := by
  ext <;> simp

/-- ORACLE: spectral-theory/GaussianPrimes.v : prime1_splits.
A prime `p ≡ 1 (mod 4)` splits as `(a + bi)(a − bi)` with `a + bi` irreducible of norm `p`. -/
theorem prime1_splits (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃ a b : ℤ, ZIirreducible ⟨a, b⟩ ∧ ZInorm (-1) ⟨a, b⟩ = p ∧
      ZtoZI p = ZImul ⟨a, b⟩ (ZIconj ⟨a, b⟩) := by
  obtain ⟨a, b, hab⟩ := SumTwoSquaresConverse.sum2_prime1 p hp hmod
  have hN : ZInorm (-1) ⟨a, b⟩ = p := by rw [ZInorm_neg1]; exact hab.symm
  refine ⟨a, b, norm_prime_irreducible _ ?_, hN, ?_⟩
  · rw [hN]; exact (EuclidPrimes.zprime_natCast_iff p).2 hp
  · rw [ZImul, ZImulg_conj, hN]

/-- ORACLE: spectral-theory/GaussianPrimes.v : prime3_inert.
A prime `p ≡ 3 (mod 4)` stays irreducible in `ℤ[i]`. -/
theorem prime3_inert (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) : ZIirreducible (ZtoZI p) := by
  haveI := Fact.mk hp
  exact (ZIirreducible_natPrime_iff p).2 hmod

/-- The honest form of `prime3_inert`: a rational prime is prime in `ℤ[i]` iff `p ≡ 3 (4)`. -/
theorem prime_natCast_iff (p : ℕ) (hp : p.Prime) : Prime (p : GaussianInt) ↔ p % 4 = 3 := by
  haveI := Fact.mk hp
  exact GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

/-- A rational prime is a norm from `ℤ[i]` (it splits or ramifies) iff `p % 4 ≠ 3`. -/
theorem exists_norm_eq_iff (p : ℕ) (hp : p.Prime) :
    (∃ π : GaussianInt, π.norm = p) ↔ p % 4 ≠ 3 := by
  rw [← sum2_prime_iff p hp, sum2_iff_gaussianInt_norm]
  exact ⟨fun ⟨π, h⟩ => ⟨π, h.symm⟩, fun ⟨π, h⟩ => ⟨π, h.symm⟩⟩

/-- An element of `ℤ[i]` whose norm is a rational prime is a Gaussian prime. -/
theorem prime_of_norm_eq (π : GaussianInt) (p : ℕ) (hp : p.Prime) (h : π.norm = p) :
    Prime π :=
  (irreducible_of_prime_norm π (by rw [h]; exact Nat.prime_iff_prime_int.mp hp)).prime

/-- ORACLE: spectral-theory/GaussianPrimes.v : gaussian_prime_classification. -/
theorem gaussian_prime_classification :
    (∀ pi : ZI, ZPrime (ZInorm (-1) pi) → ZIirreducible pi) ∧
    ZIirreducible ⟨1, 1⟩ ∧ ZtoZI 2 = ZImul ⟨1, 1⟩ (ZIconj ⟨1, 1⟩) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∃ a b : ℤ, ZIirreducible ⟨a, b⟩ ∧ ZInorm (-1) ⟨a, b⟩ = p ∧
        ZtoZI p = ZImul ⟨a, b⟩ (ZIconj ⟨a, b⟩)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ZIirreducible (ZtoZI p)) :=
  ⟨norm_prime_irreducible, two_ramifies, two_eq, prime1_splits, prime3_inert⟩

end TDLean.Spectral.GaussianPrimes
