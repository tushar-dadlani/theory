/-
  TDLean.Spectral.GaussianIrreducible

  ORACLE: spectral-theory/GaussianIrreducible.v

  WHAT IS PROVED. On the Rocq Gaussian integers `ZI`:
  * units: `ZIunit u := ∃ v, u·v = 1`; `ZIunit_norm` (units are the norm-1 elements),
    `ZIunit_cases` (`u ∈ {1, −1, i, −i}`), `ZI1_unit`;
  * integral domain: `ZI_no_zero_div`, `ZImul_cancel_l`;
  * associates `ZIassoc a b := ∃ u unit, b = a·u`: `ZIassoc_dvd`, `dvd_antisym_assoc`;
  * irreducibles `ZIirreducible p` (non-unit, nonzero, every factorisation has a unit
    factor) and Euclid's lemma `ZI_euclid_lemma : p irreducible, p ∣ ab → p ∣ a ∨ p ∣ b`.
  All 8 results ported (and the 3 definitions).

  MATHLIB IDENTIFICATIONS. Under `GaussianIntegers.toGaussianInt : ZI ≃ ℤ[i]`
  (multiplicative: `toGaussianInt_mul`; divisibility: `GaussianGCD.ZIdvd_iff_dvd`):
  * `ZIunit_iff_isUnit : ZIunit u ↔ IsUnit (toGaussianInt u)`;
  * `ZIassoc_iff_associated : ZIassoc a b ↔ Associated (toGaussianInt a) (toGaussianInt b)`;
  * `ZIirreducible_iff_irreducible : ZIirreducible p ↔ Irreducible (toGaussianInt p)`, and
    `ZIirreducible_iff_prime : … ↔ Prime (toGaussianInt p)` (ℤ[i] is a Euclidean domain,
    so a UFD). Euclid's lemma is then `Prime.dvd_or_dvd`.
  * For a rational prime `p`: `ZIirreducible (ZtoZI p) ↔ p % 4 = 3`
    (`ZIirreducible_natPrime_iff`, from `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`).

  FINDINGS. All true and correctly stated. In `ZIirreducible` the clause `p ≠ 0` is
  redundant (`0 = 0·0` with `0` not a unit) but harmless. The Rocq proof of Euclid's lemma
  goes through Bézout (`GaussianGCD.ZI_bezout`); here it is irreducible ⇒ prime in a UFD.
  Axioms: L1.
-/
import TDLean.Spectral.GaussianIntegers
import TDLean.Spectral.GaussianDivision
import TDLean.Spectral.GaussianGCD
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

namespace TDLean.Spectral.GaussianIrreducible

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD

private theorem gi_zero : toGaussianInt ZI0 = 0 := toZsqrtd_zero _
private theorem gi_one : toGaussianInt ZI1 = 1 := toZsqrtd_one _
private theorem gi_sub (a b : ZI) :
    toGaussianInt (ZIsub a b) = toGaussianInt a - toGaussianInt b := toZsqrtd_sub _ a b
private theorem gi_eq_zero (a : ZI) : toGaussianInt a = 0 ↔ a = ZI0 := by
  rw [← gi_zero, toGaussianInt.injective.eq_iff]

/-! ## §1 units -/

/-- ORACLE (definition): spectral-theory/GaussianIrreducible.v : ZIunit. -/
def ZIunit (u : ZI) : Prop := ∃ v, ZImul u v = ZI1

/-- `ZIunit` is mathlib's `IsUnit` in `ℤ[i]`. -/
theorem ZIunit_iff_isUnit (u : ZI) : ZIunit u ↔ IsUnit (toGaussianInt u) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨toGaussianInt v, by rw [← toGaussianInt_mul, hv, gi_one]⟩
  · rintro ⟨w, hw⟩
    refine ⟨toGaussianInt.symm w, toGaussianInt.injective ?_⟩
    rw [toGaussianInt_mul, Equiv.apply_symm_apply, hw, gi_one]

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZIunit_norm. -/
theorem ZIunit_norm (u : ZI) : ZIunit u ↔ ZInorm (-1) u = 1 := by
  rw [ZIunit_iff_isUnit, isUnit_toGaussianInt_iff]

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZIunit_cases. -/
theorem ZIunit_cases (u : ZI) (hu : ZIunit u) :
    u = ZI1 ∨ u = ZIopp ZI1 ∨ u = ZIi ∨ u = ZIopp ZIi :=
  gaussian_units u ((ZIunit_norm u).1 hu)

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZI1_unit. -/
theorem ZI1_unit : ZIunit ZI1 := ⟨ZI1, by ext <;> simp [ZImul, ZImulg, ZI1]⟩

/-! ## §2 integral domain -/

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZI_no_zero_div. -/
theorem ZI_no_zero_div (a z : ZI) (haz : ZImul a z = ZI0) (ha : a ≠ ZI0) : z = ZI0 := by
  have h := congrArg toGaussianInt haz
  rw [toGaussianInt_mul, gi_zero, mul_eq_zero, gi_eq_zero, gi_eq_zero] at h
  exact h.resolve_left ha

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZImul_cancel_l. -/
theorem ZImul_cancel_l (a x y : ZI) (ha : a ≠ ZI0) (h : ZImul a x = ZImul a y) : x = y := by
  have h' := congrArg toGaussianInt h
  rw [toGaussianInt_mul, toGaussianInt_mul] at h'
  exact toGaussianInt.injective
    (mul_left_cancel₀ (fun h0 => ha ((gi_eq_zero a).1 h0)) h')

/-! ## §3 associates -/

/-- ORACLE (definition): spectral-theory/GaussianIrreducible.v : ZIassoc. -/
def ZIassoc (a b : ZI) : Prop := ∃ u, ZIunit u ∧ b = ZImul a u

/-- `ZIassoc` is mathlib's `Associated` in `ℤ[i]`. -/
theorem ZIassoc_iff_associated (a b : ZI) :
    ZIassoc a b ↔ Associated (toGaussianInt a) (toGaussianInt b) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := (ZIunit_iff_isUnit u).1 hu
    exact ⟨w, by rw [hw, toGaussianInt_mul]⟩
  · rintro ⟨w, hw⟩
    refine ⟨toGaussianInt.symm w, (ZIunit_iff_isUnit _).2 (by simp), ?_⟩
    apply toGaussianInt.injective
    rw [toGaussianInt_mul, Equiv.apply_symm_apply, hw]

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZIassoc_dvd. -/
theorem ZIassoc_dvd (a b : ZI) (h : ZIassoc a b) : ZIdvd a b ∧ ZIdvd b a := by
  have h' := (ZIassoc_iff_associated a b).1 h
  rw [ZIdvd_iff_dvd, ZIdvd_iff_dvd]
  exact ⟨h'.dvd, h'.symm.dvd⟩

/-- ORACLE: spectral-theory/GaussianIrreducible.v : dvd_antisym_assoc.
(`a ≠ 0` is not needed: `Associated` of mutual divisors holds in any domain.) -/
theorem dvd_antisym_assoc (a b : ZI) (_ha : a ≠ ZI0) (hab : ZIdvd a b) (hba : ZIdvd b a) :
    ZIassoc a b := by
  rw [ZIassoc_iff_associated]
  exact associated_of_dvd_dvd ((ZIdvd_iff_dvd a b).1 hab) ((ZIdvd_iff_dvd b a).1 hba)

/-! ## §4 irreducibles and Euclid's lemma -/

/-- ORACLE (definition): spectral-theory/GaussianIrreducible.v : ZIirreducible. -/
def ZIirreducible (p : ZI) : Prop :=
  ¬ ZIunit p ∧ p ≠ ZI0 ∧ ∀ a b, p = ZImul a b → ZIunit a ∨ ZIunit b

/-- `ZIirreducible` is mathlib's `Irreducible` in `ℤ[i]`. -/
theorem ZIirreducible_iff_irreducible (p : ZI) :
    ZIirreducible p ↔ Irreducible (toGaussianInt p) := by
  rw [irreducible_iff, ZIirreducible, ZIunit_iff_isUnit]
  constructor
  · rintro ⟨hnu, -, hf⟩
    refine ⟨hnu, fun x y hxy => ?_⟩
    have := hf (toGaussianInt.symm x) (toGaussianInt.symm y) (toGaussianInt.injective (by
      rw [toGaussianInt_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]))
    simpa [ZIunit_iff_isUnit] using this
  · rintro ⟨hnu, hf⟩
    refine ⟨hnu, fun h0 => ?_, fun a b hab => ?_⟩
    · subst h0
      rw [gi_zero] at hf hnu
      exact hnu ((@hf 0 0 (mul_zero 0).symm).elim id id)
    · rw [ZIunit_iff_isUnit, ZIunit_iff_isUnit]
      exact @hf (toGaussianInt a) (toGaussianInt b) (by rw [hab, toGaussianInt_mul])

/-- In `ℤ[i]` (a Euclidean domain, hence a UFD) irreducible is prime. -/
theorem ZIirreducible_iff_prime (p : ZI) : ZIirreducible p ↔ Prime (toGaussianInt p) := by
  rw [ZIirreducible_iff_irreducible, UniqueFactorizationMonoid.irreducible_iff_prime]

/-- ORACLE: spectral-theory/GaussianIrreducible.v : ZI_euclid_lemma.
An irreducible dividing a product divides a factor. -/
theorem ZI_euclid_lemma (p a b : ZI) (hp : ZIirreducible p) (hpab : ZIdvd p (ZImul a b)) :
    ZIdvd p a ∨ ZIdvd p b := by
  rw [ZIdvd_iff_dvd, toGaussianInt_mul] at hpab
  rw [ZIdvd_iff_dvd, ZIdvd_iff_dvd]
  exact ((ZIirreducible_iff_prime p).1 hp).dvd_or_dvd hpab

/-- A rational prime `p` stays irreducible in `ℤ[i]` iff `p ≡ 3 (mod 4)`. -/
theorem ZIirreducible_natPrime_iff (p : ℕ) [Fact p.Prime] :
    ZIirreducible (ZtoZI p) ↔ p % 4 = 3 := by
  rw [ZIirreducible_iff_prime, ← GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime]
  have : toGaussianInt (ZtoZI p) = ((p : ℕ) : GaussianInt) := by
    rw [toGaussianInt, toZsqrtd_ZtoZI, Int.cast_natCast]
  rw [this]

end TDLean.Spectral.GaussianIrreducible
