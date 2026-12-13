/-
  TDLean.Experiments.CoqCover1 -- unnamed-results wave (agAB), experiments/plddt_spectral.

  The finite-sum helpers `rsum` (over `ℝ`, `Gershgorin.v`) and `gsum` (over `ℤ`, `Spectral.v`)
  are `Finset.range` sums; their lemmas are mathlib's big-operator lemmas, restated here with
  the Coq names.

  Tier: L1 at most (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace TDLean.Experiments.CoqCover1

open Finset

/-- ORACLE (definition): experiments/plddt_spectral/coq/Gershgorin.v : rsum. -/
noncomputable def rsum (n : ℕ) (g : ℕ → ℝ) : ℝ := ∑ j ∈ range n, g j

/-- ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : rsum_ext -/
theorem rsum_ext (n : ℕ) (f g : ℕ → ℝ) (h : ∀ j, j < n → f j = g j) : rsum n f = rsum n g :=
  sum_congr rfl fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : rsum_le -/
theorem rsum_le (n : ℕ) (f g : ℕ → ℝ) (h : ∀ j, j < n → f j ≤ g j) : rsum n f ≤ rsum n g :=
  sum_le_sum fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : rsum_scal_r -/
theorem rsum_scal_r (n : ℕ) (g : ℕ → ℝ) (a : ℝ) : rsum n (fun j => g j * a) = rsum n g * a :=
  (sum_mul _ _ _).symm

/-- ORACLE (definition): experiments/plddt_spectral/coq/Spectral.v : gsum. -/
def gsum (n : ℕ) (g : ℕ → ℤ) : ℤ := ∑ j ∈ range n, g j

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_ext -/
theorem gsum_ext (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j = g j) : gsum n f = gsum n g :=
  sum_congr rfl fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_zero -/
theorem gsum_zero (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → g j = 0) : gsum n g = 0 :=
  sum_eq_zero fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_le -/
theorem gsum_le (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j ≤ g j) : gsum n f ≤ gsum n g :=
  sum_le_sum fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_nonneg -/
theorem gsum_nonneg (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → 0 ≤ g j) : 0 ≤ gsum n g :=
  sum_nonneg fun j hj => h j (mem_range.1 hj)

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_split -/
theorem gsum_split {n i : ℕ} (g : ℕ → ℤ) (hi : i < n) :
    gsum n g = g i + gsum n (fun j => if i = j then 0 else g j) := by
  unfold gsum
  rw [← add_sum_erase _ _ (mem_range.2 hi),
    ← add_sum_erase (range n) (fun j => if i = j then (0 : ℤ) else g j) (mem_range.2 hi)]
  simp only [↓reduceIte, zero_add]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj).symm])

/-- ORACLE: experiments/plddt_spectral/coq/Spectral.v : gsum_two_points -/
theorem gsum_two_points {n p q : ℕ} (g : ℕ → ℤ) (hp : p < n) (hq : q < n) (hpq : p ≠ q)
    (hz : ∀ j, j < n → j ≠ p → j ≠ q → g j = 0) : gsum n g = g p + g q :=
  sum_eq_add_of_mem p q (mem_range.2 hp) (mem_range.2 hq) hpq
    fun j hj hne => hz j (mem_range.1 hj) hne.1 hne.2

end TDLean.Experiments.CoqCover1
