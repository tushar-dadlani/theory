/-
  TDLean.Spectral.GaussianGCD

  ORACLE: spectral-theory/GaussianGCD.v

  WHAT IS PROVED. Divisibility `ZIdvd a b := ∃ c, b = a · c` on the Rocq Gaussian integers
  `ZI` (product `ZImul`) is reflexive, transitive, `a ∣ 0`, and closed under left
  multiplication, sums and differences (`ZIdvd_refl` … `ZIdvd_trans`); `ZI` has decidable
  equality (`ZI_eq_dec`); and every pair `x, y` has a Bézout gcd: some `g = u x + v y` divides
  `x` and `y` and is divisible by every common divisor (`ZI_bezout`, `ZI_gcd_lincomb`).
  All 8 results ported (plus the `ZI_eq_dec` definition).

  MATHLIB IDENTIFICATIONS. Under `GaussianIntegers.toGaussianInt : ZI ≃ ℤ[i]`:
  * `ZIdvd a b ↔ toGaussianInt a ∣ toGaussianInt b` (`ZIdvd_iff_dvd`), mathlib's `Dvd` on the
    commutative ring `GaussianInt`.
  * The Rocq gcd is mathlib's: since `GaussianDivision` identified `ZIdiv`/`ZImod` with the `/`,
    `%` of mathlib's `EuclideanDomain ℤ[i]`, the witness of `ZI_bezout` can be taken to be
    `EuclideanDomain.gcd` with Bézout coefficients `gcdA`, `gcdB` (`ZI_bezout_mathlib`:
    `g = gcd x y`, `u = gcdA x y`, `v = gcdB x y`). Moreover every `g` with the Rocq universal
    property is associated to `EuclideanDomain.gcd x y` (`ZI_bezout_associated`), so the Rocq
    gcd is unique up to the units `±1, ±i`.

  FINDINGS. All statements true and correctly stated; nothing vacuous. The Rocq proof is the
  Euclidean algorithm by well-founded induction on the norm; the Lean proof reads the witness
  off mathlib's `EuclideanDomain.gcd`, whose recursion is the same algorithm (on mathlib's `%`,
  which is Rocq's `ZImod`). Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`
  (L1).
-/
import TDLean.Spectral.GaussianDivision
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.EuclideanDomain.Basic

namespace TDLean.Spectral.GaussianGCD

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision

/-! ## §1 divisibility in `ℤ[i]` -/

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd. Divisibility in the Rocq `ZI`. -/
def ZIdvd (a b : ZI) : Prop := ∃ c, b = ZImul a c


private theorem gi_add (a b : ZI) :
    toGaussianInt (ZIadd a b) = toGaussianInt a + toGaussianInt b := toZsqrtd_add _ a b
private theorem gi_sub (a b : ZI) :
    toGaussianInt (ZIsub a b) = toGaussianInt a - toGaussianInt b := toZsqrtd_sub _ a b
private theorem gi_zero : toGaussianInt ZI0 = 0 := toZsqrtd_zero _

/-- `ZIdvd` is mathlib's divisibility on `GaussianInt`. -/
theorem ZIdvd_iff_dvd (a b : ZI) : ZIdvd a b ↔ toGaussianInt a ∣ toGaussianInt b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨toGaussianInt c, toGaussianInt_mul a c⟩
  · rintro ⟨c, hc⟩
    refine ⟨toGaussianInt.symm c, toGaussianInt.injective ?_⟩
    rw [toGaussianInt_mul, Equiv.apply_symm_apply, hc]

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_refl. -/
theorem ZIdvd_refl (a : ZI) : ZIdvd a a := (ZIdvd_iff_dvd a a).2 dvd_rfl

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_0_r. -/
theorem ZIdvd_0_r (a : ZI) : ZIdvd a ZI0 :=
  (ZIdvd_iff_dvd _ _).2 (by rw [gi_zero]; exact dvd_zero _)

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_mul_r. -/
theorem ZIdvd_mul_r (a b c : ZI) (h : ZIdvd a b) : ZIdvd a (ZImul c b) := by
  rw [ZIdvd_iff_dvd, toGaussianInt_mul] at *
  exact Dvd.dvd.mul_left h _

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_add. -/
theorem ZIdvd_add (a b c : ZI) (hb : ZIdvd a b) (hc : ZIdvd a c) : ZIdvd a (ZIadd b c) := by
  rw [ZIdvd_iff_dvd, gi_add] at *
  exact dvd_add hb hc

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_sub. -/
theorem ZIdvd_sub (a b c : ZI) (hb : ZIdvd a b) (hc : ZIdvd a c) : ZIdvd a (ZIsub b c) := by
  rw [ZIdvd_iff_dvd, gi_sub] at *
  exact dvd_sub hb hc

/-- ORACLE: spectral-theory/GaussianGCD.v : ZIdvd_trans. -/
theorem ZIdvd_trans (a b c : ZI) (hab : ZIdvd a b) (hbc : ZIdvd b c) : ZIdvd a c := by
  rw [ZIdvd_iff_dvd] at *
  exact hab.trans hbc

/-- ORACLE: spectral-theory/GaussianGCD.v : ZI_eq_dec. Decidable equality on `ZI`. -/
def ZI_eq_dec (a b : ZI) : Decidable (a = b) :=
  decidable_of_iff (a.zRe = b.zRe ∧ a.zIm = b.zIm)
    ⟨fun h => ZIeq a b h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-! ## §2 Bézout / gcd, read off mathlib's `EuclideanDomain ℤ[i]` -/

/-- The Rocq Bézout property with mathlib's witnesses: `g = gcd x y`, `u = gcdA x y`,
`v = gcdB x y` (transported back to `ZI`). -/
theorem ZI_bezout_mathlib (x y : ZI) :
    let g := toGaussianInt.symm (EuclideanDomain.gcd (toGaussianInt x) (toGaussianInt y))
    (ZIdvd g x ∧ ZIdvd g y)
    ∧ g = ZIadd
        (ZImul (toGaussianInt.symm (EuclideanDomain.gcdA (toGaussianInt x) (toGaussianInt y))) x)
        (ZImul (toGaussianInt.symm (EuclideanDomain.gcdB (toGaussianInt x) (toGaussianInt y))) y)
    ∧ (∀ c, ZIdvd c x → ZIdvd c y → ZIdvd c g) := by
  intro g
  simp only [g, ZIdvd_iff_dvd]
  refine ⟨⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩, ?_,
    fun c hx hy => EuclideanDomain.dvd_gcd hx hy⟩
  apply toGaussianInt.injective
  rw [gi_add, toGaussianInt_mul, toGaussianInt_mul, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, EuclideanDomain.gcd_eq_gcd_ab]
  ring

/-- ORACLE: spectral-theory/GaussianGCD.v : ZI_bezout. -/
theorem ZI_bezout (y x : ZI) : ∃ g, (ZIdvd g x ∧ ZIdvd g y)
    ∧ (∃ u v, g = ZIadd (ZImul u x) (ZImul v y))
    ∧ (∀ c, ZIdvd c x → ZIdvd c y → ZIdvd c g) := by
  obtain ⟨h1, h2, h3⟩ := ZI_bezout_mathlib x y
  exact ⟨_, h1, ⟨_, _, h2⟩, h3⟩

/-- ORACLE: spectral-theory/GaussianGCD.v : ZI_gcd_lincomb. -/
theorem ZI_gcd_lincomb (x y : ZI) : ∃ g u v, g = ZIadd (ZImul u x) (ZImul v y) ∧
    ZIdvd g x ∧ ZIdvd g y ∧ (∀ c, ZIdvd c x → ZIdvd c y → ZIdvd c g) := by
  obtain ⟨g, ⟨hx, hy⟩, ⟨u, v, huv⟩, hc⟩ := ZI_bezout y x
  exact ⟨g, u, v, huv, hx, hy, hc⟩

/-- Uniqueness: any `g` with the Rocq gcd property is associated (differs by a unit
`±1, ±i`) to mathlib's `EuclideanDomain.gcd`. -/
theorem ZI_bezout_associated (x y g : ZI) (hx : ZIdvd g x) (hy : ZIdvd g y)
    (hc : ∀ c, ZIdvd c x → ZIdvd c y → ZIdvd c g) :
    Associated (toGaussianInt g) (EuclideanDomain.gcd (toGaussianInt x) (toGaussianInt y)) := by
  apply associated_of_dvd_dvd
  · rw [ZIdvd_iff_dvd] at hx hy
    exact EuclideanDomain.dvd_gcd hx hy
  · have := hc (toGaussianInt.symm (EuclideanDomain.gcd (toGaussianInt x) (toGaussianInt y)))
      ((ZI_bezout_mathlib x y).1.1) ((ZI_bezout_mathlib x y).1.2)
    rwa [ZIdvd_iff_dvd, Equiv.apply_symm_apply] at this

end TDLean.Spectral.GaussianGCD
