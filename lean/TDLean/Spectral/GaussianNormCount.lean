/-
  TDLean.Spectral.GaussianNormCount

  ORACLE: spectral-theory/GaussianNormCount.v

  WHAT IS PROVED. Two results. `length_filter_map` (filtering a mapped list is filtering by
  the composite predicate) and `r2_as_gnorm`: `R2Count.r2 n` — the number of pairs `(a, b)` in
  the box `[−⌊√n⌋, ⌊√n⌋]²` with `a² + b² = n` — equals the number of `z` in the Gaussian box
  `gbox ⌊√n⌋` (`GaussianFactorization.gbox`) with `ZInorm (-1) z = n`. It is a re-reading of the
  same list under `(a, b) ↦ a + bi`; nothing about factorisation is proved here.

  MATHLIB IDENTIFICATIONS. `normSet n = {z : GaussianInt | z.norm = n}`; it is finite
  (`normSet_finite`) and `r2 n = (normSet n).ncard` (`r2_eq_ncard_normSet`, from wave 9's
  `R2Count.r2_eq_card_gaussianInt`). `gnorm_count_eq_ncard` closes the triangle: the Rocq
  box count is `ncard (normSet n)` for every `n`. `ZInorm (-1)` is `Zsqrtd.norm` under
  `toGaussianInt` (`GaussianIntegers.toGaussianInt_norm`).

  This set is what `GaussianPrimePowerCount` and `JacobiRHS` count; `JacobiRHS.jacobi_two_squares`
  proves `r₂(n) = 4 ∑_{d ∣ n} χ₄(d)` for every `n ≥ 1` from it.

  FINDINGS. True as stated; nothing vacuous. Rocq "AXIOM-FREE"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.R2Count
import TDLean.Spectral.GaussianFactorization
import Mathlib.Data.Set.Card

namespace TDLean.Spectral.GaussianNormCount

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianFactorization
  TDLean.Spectral.R2Count

/-- ORACLE: spectral-theory/GaussianNormCount.v : length_filter_map. -/
theorem length_filter_map {A B : Type*} (f : A → B) (g : B → Bool) (l : List A) :
    ((l.map f).filter g).length = (l.filter fun a => g (f a)).length := by
  rw [List.filter_map, List.length_map]; rfl

/-- ORACLE: spectral-theory/GaussianNormCount.v : r2_as_gnorm.
`r₂(n)` is the number of Gaussian integers of norm `n` in the box `gbox ⌊√n⌋`. -/
theorem r2_as_gnorm (n : ℤ) :
    r2 n = ((gbox (Int.sqrt n).toNat).filter fun z => decide (ZInorm (-1) z = n)).length := by
  unfold r2 reps boxpairs gbox
  rw [length_filter_map]
  have hz : R2Count.zbox = zrange := rfl
  rw [hz]
  congr 1
  apply List.filter_congr
  intro ab _
  simp [ZInorm]

/-! ## mathlib: the norm-`n` set of `ℤ[i]` -/

/-- The Gaussian integers of norm `n`. -/
def normSet (n : ℤ) : Set GaussianInt := {z | z.norm = n}

theorem mem_normSet {n : ℤ} {z : GaussianInt} : z ∈ normSet n ↔ z.norm = n := Iff.rfl

/-- There are finitely many Gaussian integers of a given norm. -/
theorem normSet_finite (n : ℤ) : (normSet n).Finite := by
  refine ((Finset.Icc (-n) n ×ˢ Finset.Icc (-n) n).finite_toSet.image
    fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt)).subset ?_
  intro z hz
  rw [mem_normSet, Zsqrtd.norm_def] at hz
  refine ⟨(z.re, z.im), ?_, rfl⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im, mul_self_nonneg (z.re - 1),
      mul_self_nonneg (z.re + 1), mul_self_nonneg (z.im - 1), mul_self_nonneg (z.im + 1)]

/-- `r₂(n) = #{z ∈ ℤ[i] : N z = n}` as a `Set.ncard`. -/
theorem r2_eq_ncard_normSet (n : ℤ) : r2 n = (normSet n).ncard := by
  rw [r2_eq_card_gaussianInt, Set.ncard_def]; rfl

/-- The Rocq box count is the cardinality of `normSet n`. -/
theorem gnorm_count_eq_ncard (n : ℤ) :
    ((gbox (Int.sqrt n).toNat).filter fun z => decide (ZInorm (-1) z = n)).length =
      (normSet n).ncard := by
  rw [← r2_as_gnorm, r2_eq_ncard_normSet]

end TDLean.Spectral.GaussianNormCount
