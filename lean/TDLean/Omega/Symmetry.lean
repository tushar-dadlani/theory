/-
  TDLean.Omega.Symmetry -- cyclic symmetry of ⟨n, m, p⟩, and rectangular bounds on ω (L3).

  NOT a cross-verification file and NOT imported by TDLean.lean.

  The matrix multiplication tensor is invariant under cycling its three formats: an
  algorithm for ⟨n, m, p⟩ gives one for ⟨m, p, n⟩ with the same number of products
  (`Alg.cyc`; only commutativity of K is used). Taking the Kronecker product of the three
  rotations gives a SQUARE algorithm: `R(nmp) ≤ rk⟨n,m,p⟩³`, hence

      ω ≤ 3 · log_{nmp} r     whenever ⟨n, m, p⟩ has an r-product algorithm.

  `Alg.bsum` names the Brent sum so that the same index bookkeeping serves both exact
  algorithms here and approximate (border-rank) algorithms in `Omega.Border`.
-/
import TDLean.Omega.Exponent

namespace TDLean.Omega

open Finset Function

namespace Alg

variable {K : Type*} [CommRing K]
variable {I J L ι : Type*} [Fintype ι]

/-- The Brent sum at one index tuple. `Valid` says it equals the Kronecker delta. -/
def bsum (A : Alg K I J L ι) (i : I) (j j' : J) (l : L) (a : I) (b : L) : K :=
  ∑ t, A.U t i j * A.V t j' l * A.W t a b

/-- Rotate the format `(I, J, L) ↦ (J, L, I)`. -/
def cyc (A : Alg K I J L ι) : Alg K J L I ι :=
  ⟨fun t x y => A.V t x y, fun t y z => A.W t z y, fun t a b => A.U t b a⟩

/-- The rotated algorithm's Brent sum is the original's at permuted indices. -/
theorem bsum_cyc (A : Alg K I J L ι) (x : J) (y y' : L) (z : I) (a : J) (b : I) :
    A.cyc.bsum x y y' z a b = A.bsum b a x y z y' := by
  simp only [bsum, cyc]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem Valid.cyc {A : Alg K I J L ι} (h : A.Valid) : A.cyc.Valid := by
  intro x y y' z a b
  have := A.bsum_cyc x y y' z a b
  simp only [bsum] at this
  rw [this, h]
  by_cases h1 : y = y' <;> by_cases h2 : x = a <;> by_cases h3 : z = b <;>
    simp [h1, h2, h3, eq_comm]

end Alg

section Rect

variable {K : Type*} [CommRing K]
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

set_option linter.unusedFintypeInType false

/-- Rank is invariant under cycling the format (one direction suffices: apply thrice). -/
theorem rk_cyc_le : rk K J L I ≤ rk K I J L := by
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := I) (J := J) (L := L)
  simpa using rk_le _ hA.cyc

theorem rk_cyc : rk K J L I = rk K I J L :=
  le_antisymm rk_cyc_le (rk_cyc_le.trans rk_cyc_le)

end Rect

section Square

variable {K : Type*} [CommRing K]

/-- **Symmetrisation.** `R(nmp) ≤ rk⟨n, m, p⟩³`: the Kronecker product of the three
    rotations of ⟨n, m, p⟩ is ⟨nmp, nmp, nmp⟩ up to reindexing. -/
theorem R_le_rk_cube (n m p : ℕ) :
    R K (n * m * p) ≤ rk K (Fin n) (Fin m) (Fin p) ^ 3 := by
  set ρ := rk K (Fin n) (Fin m) (Fin p)
  have h2 : rk K (Fin m) (Fin p) (Fin n) = ρ := rk_cyc
  have h3 : rk K (Fin p) (Fin n) (Fin m) = ρ := by rw [rk_cyc, rk_cyc]
  have e1 : Fin (n * m * p) ≃ (Fin n × Fin m) × Fin p :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  have e2 : Fin (n * m * p) ≃ (Fin m × Fin p) × Fin n :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have e3 : Fin (n * m * p) ≃ (Fin p × Fin n) × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  calc R K (n * m * p)
      ≤ rk K ((Fin n × Fin m) × Fin p) ((Fin m × Fin p) × Fin n) ((Fin p × Fin n) × Fin m) :=
        rk_mono e1.injective e2.injective e3.injective
    _ ≤ rk K (Fin n × Fin m) (Fin m × Fin p) (Fin p × Fin n) * rk K (Fin p) (Fin n) (Fin m) :=
        rk_prod_le
    _ ≤ (ρ * ρ) * ρ := by
        rw [h3]
        exact Nat.mul_le_mul_right _ (rk_prod_le.trans_eq (by rw [h2]))
    _ = ρ ^ 3 := by ring

end Square

/-- **ω from a rectangular algorithm.** If ⟨n, m, p⟩ (with nmp ≥ 2) has an r-product
    algorithm, then `ω ≤ 3 · log_{nmp} r`. -/
theorem omega_le_rect {K : Type*} [Field K] {n m p r : ℕ} (hk : 2 ≤ n * m * p) (hr : 1 ≤ r)
    (h : rk K (Fin n) (Fin m) (Fin p) ≤ r) :
    omega K ≤ 3 * Real.logb (n * m * p : ℕ) r := by
  have hR : R K (n * m * p) ≤ r ^ 3 :=
    (R_le_rk_cube n m p).trans (Nat.pow_le_pow_left h 3)
  have := omega_le_logb (K := K) hk (Nat.one_le_pow _ _ hr) hR
  simpa [Real.logb_pow] using this

end TDLean.Omega
