/-
  TDLean.Spectral.ProductFTC

  ORACLE: spectral-theory/ProductFTC.v

  WHAT IS PROVED. All 11 Rocq results. On `ℕ × ℕ` (the divisor lattice of `p^m q^n`, a
  product of two chains), the double sum `Z2 f m n = Σ_{i≤m} Σ_{j≤n} f i j` and the double
  backward difference `M2` are mutually inverse: `ftc2_1 : M2 (Z2 f) = f`,
  `ftc2_2 : Z2 (M2 g) = g`, `product_ftc` (both). Ingredients: linearity and extensionality
  of the 1D transforms (`qsum_sub`, `zeta_t_sub`, `zeta_t_ext`, `mobius_t_ext`), their
  commuting across coordinates (`mobius_zeta_comm`, `zeta_mobius_comm`), and the one-step
  collapses `inner1`, `inner2`; then twice the 1D FTC (`PosetMobiusFTC.ftc_1`, `ftc_2`).

  MATHLIB IDENTIFICATIONS. `Z2 f m n = ∑ y ∈ Iic (m, n), f y.1 y.2` in the locally finite
  order `ℕ × ℕ` (`Z2_eq_sum_Iic`), and `M2` is mathlib's poset Möbius inversion there:
  `M2 g m n = ∑ y ∈ Iic (m, n), IncidenceAlgebra.mu ℚ y (m, n) * g y.1 y.2`
  (`M2_eq_incidence_mu`, from `IncidenceAlgebra.moebius_inversion_bot`); mathlib's
  `IncidenceAlgebra.mu_prod_mu` says that this `μ` is the product of the two chain `μ`s
  (`mu_prod_eq`), which is the content of "the 1D transforms commute".

  FINDINGS. All true as stated, not vacuous. Rocq's `==` on `Q` is `=` on `ℚ`.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PosetMobiusFTC

namespace TDLean.Spectral.ProductFTC

open Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PosetMobiusFTC

/-! ## 1. Linearity of the 1D transforms -/

/-- ORACLE: spectral-theory/ProductFTC.v : qsum_sub. -/
theorem qsum_sub (a b : ℕ → ℚ) (l : List ℕ) :
    qsum (l.map fun i => a i - b i) = qsum (l.map a) - qsum (l.map b) := by
  induction l with
  | nil => simp [qsum]
  | cons x l ih => simp only [List.map_cons, qsum, ih]; ring

/-- ORACLE: spectral-theory/ProductFTC.v : zeta_t_sub. -/
theorem zeta_t_sub (a b : ℕ → ℚ) (m : ℕ) :
    zeta_t (fun i => a i - b i) m = zeta_t a m - zeta_t b m := qsum_sub a b _

/-- ORACLE: spectral-theory/ProductFTC.v : zeta_t_ext. -/
theorem zeta_t_ext (a b : ℕ → ℚ) (m : ℕ) (H : ∀ k, a k = b k) : zeta_t a m = zeta_t b m := by
  rw [funext H]

/-- ORACLE: spectral-theory/ProductFTC.v : mobius_t_ext. -/
theorem mobius_t_ext (a b : ℕ → ℚ) (n : ℕ) (H : ∀ k, a k = b k) :
    mobius_t a n = mobius_t b n := by
  rw [funext H]

/-! ## 2. The 1D transforms commute across coordinates -/

/-- ORACLE: spectral-theory/ProductFTC.v : mobius_zeta_comm. -/
theorem mobius_zeta_comm (h : ℕ → ℕ → ℚ) (a c : ℕ) :
    mobius_t (fun k => zeta_t (fun i => h i k) a) c
      = zeta_t (fun i => mobius_t (fun k => h i k) c) a := by
  rcases c with _ | d
  · rfl
  · simp only [mobius_t]; rw [zeta_t_sub]

/-- ORACLE: spectral-theory/ProductFTC.v : zeta_mobius_comm. -/
theorem zeta_mobius_comm (h : ℕ → ℕ → ℚ) (a c : ℕ) :
    zeta_t (fun k => mobius_t (fun i => h i k) c) a
      = mobius_t (fun i => zeta_t (fun k => h i k) a) c := by
  rcases c with _ | d
  · rfl
  · simp only [mobius_t]; rw [zeta_t_sub]

/-! ## 3. The 2D transforms and the 2D FTC -/

/-- ORACLE: spectral-theory/ProductFTC.v : Z2. The double divisor sum. -/
def Z2 (f : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  fun m n => zeta_t (fun i => zeta_t (fun j => f i j) n) m

/-- ORACLE: spectral-theory/ProductFTC.v : M2. The double backward difference. -/
def M2 (g : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  fun m n => mobius_t (fun i => mobius_t (fun j => g i j) n) m

/-- ORACLE: spectral-theory/ProductFTC.v : inner1. -/
theorem inner1 (f : ℕ → ℕ → ℚ) (i n : ℕ) :
    mobius_t (fun j => Z2 f i j) n = zeta_t (fun i' => f i' n) i := by
  unfold Z2
  rw [mobius_zeta_comm (fun i' j => zeta_t (fun j' => f i' j') j) i n]
  exact zeta_t_ext _ _ i fun i' => ftc_1 (fun j' => f i' j') n

/-- ORACLE: spectral-theory/ProductFTC.v : ftc2_1. `M2 (Z2 f) = f`. -/
theorem ftc2_1 (f : ℕ → ℕ → ℚ) (m n : ℕ) : M2 (Z2 f) m n = f m n := by
  unfold M2
  rw [mobius_t_ext _ (fun i => zeta_t (fun i' => f i' n) i) m (fun i => inner1 f i n)]
  exact ftc_1 (fun i' => f i' n) m

/-- ORACLE: spectral-theory/ProductFTC.v : inner2. -/
theorem inner2 (g : ℕ → ℕ → ℚ) (i n : ℕ) :
    zeta_t (fun j => M2 g i j) n = mobius_t (fun i' => g i' n) i := by
  unfold M2
  rw [zeta_mobius_comm (fun i' j => mobius_t (fun j' => g i' j') j) n i]
  exact mobius_t_ext _ _ i fun i' => ftc_2 (fun j' => g i' j') n

/-- ORACLE: spectral-theory/ProductFTC.v : ftc2_2. `Z2 (M2 g) = g`. -/
theorem ftc2_2 (g : ℕ → ℕ → ℚ) (m n : ℕ) : Z2 (M2 g) m n = g m n := by
  unfold Z2
  rw [zeta_t_ext _ (fun i => mobius_t (fun i' => g i' n) i) m (fun i => inner2 g i n)]
  exact ftc_2 (fun i' => g i' n) m

/-- ORACLE: spectral-theory/ProductFTC.v : product_ftc. -/
theorem product_ftc :
    (∀ f m n, M2 (Z2 f) m n = f m n) ∧ (∀ g m n, Z2 (M2 g) m n = g m n) :=
  ⟨ftc2_1, ftc2_2⟩

/-! ## 4. mathlib: Möbius inversion on the product order `ℕ × ℕ` -/

/-- `Z2` is the sum over the lower interval `Iic (m, n)` of `ℕ × ℕ`. -/
theorem Z2_eq_sum_Iic (f : ℕ → ℕ → ℚ) (m n : ℕ) :
    Z2 f m n = ∑ y ∈ Iic (m, n), f y.1 y.2 := by
  rw [← Finset.Iic_product_Iic, Finset.sum_product, Z2, zeta_t_eq_sum_Iic]
  exact sum_congr rfl fun i _ => zeta_t_eq_sum_Iic _ n

/-- `M2` is mathlib's Möbius inversion in the incidence algebra of `ℕ × ℕ`. -/
theorem M2_eq_incidence_mu (g : ℕ → ℕ → ℚ) (m n : ℕ) :
    M2 g m n = ∑ y ∈ Iic (m, n), IncidenceAlgebra.mu ℚ y (m, n) * g y.1 y.2 :=
  IncidenceAlgebra.moebius_inversion_bot (fun y : ℕ × ℕ => M2 g y.1 y.2)
    (fun y => g y.1 y.2)
    (fun y => by obtain ⟨a, b⟩ := y; exact (ftc2_2 g a b).symm.trans (Z2_eq_sum_Iic _ a b))
    (m, n)

/-- The Möbius function of `ℕ × ℕ` is the product of the chain Möbius functions
    (mathlib's `IncidenceAlgebra.mu_prod_mu`). -/
theorem mu_prod_eq (a b : ℕ × ℕ) :
    IncidenceAlgebra.mu ℚ a b =
      IncidenceAlgebra.mu ℚ a.1 b.1 * IncidenceAlgebra.mu ℚ a.2 b.2 := by
  rw [← IncidenceAlgebra.mu_prod_mu]; rfl

end TDLean.Spectral.ProductFTC
