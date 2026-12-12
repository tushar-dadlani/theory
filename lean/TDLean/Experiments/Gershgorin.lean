/-
  TDLean.Experiments.Gershgorin -- `experiments/plddt_spectral/coq/Gershgorin.v`: Gershgorin's
  circle theorem over ℝ, its two corollaries, and the bridge from the integer model of
  `Spectral.v` to eigenvalues.

  ORACLE: experiments/plddt_spectral/coq/Gershgorin.v

  FINDINGS.
  * `gershgorin` is **confirmed**; it is mathlib's `eigenvalue_mem_ball` (Rocq proves it from
    scratch, correctly). Its corollaries `outside_all_discs_not_eigenvalue` and
    `all_stable_implies_positive_spectrum` are confirmed.
  * **Absent in Coq**: the two halves of the development are never joined. `Spectral.v`'s
    `stability` is over ℤ and `Gershgorin.v`'s `radius` over ℝ, on different matrix types.
    `stability_pos_spectrum` connects them: if the integer stability of every residue is
    positive, every real eigenvalue of the operator is positive. This is the statement
    `bio_spectral_axioms.GershgorinCertificate` "was reaching for" (Rocq's own comment).
-/
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Algebra.BigOperators.Fin
import TDLean.Experiments.PLDDT

namespace TDLean.Experiments.Gershgorin

open Finset

variable {n : ℕ}

/-- **Gershgorin's circle theorem** (confirmed; mathlib's `eigenvalue_mem_ball`): every
  eigenvalue of a real `n × n` matrix lies in a disc centred at a diagonal entry with radius
  the off-diagonal absolute row sum.
  ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : gershgorin, exists_argmax, rsum_triangle -/
theorem gershgorin (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (h : A.mulVec v = μ • v) : ∃ i, |μ - A i i| ≤ ∑ j ∈ univ.erase i, |A i j| := by
  have hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact h), hv⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  simpa only [Real.norm_eq_abs] using hk

/-- **A value outside every disc is not an eigenvalue** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : outside_all_discs_not_eigenvalue -/
theorem outside_all_discs (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ)
    (hout : ∀ i, ¬ |μ - A i i| ≤ ∑ j ∈ univ.erase i, |A i j|) (h : A.mulVec v = μ • v) :
    v = 0 := by
  by_contra hv
  obtain ⟨i, hi⟩ := gershgorin A μ v hv h
  exact hout i hi

/-- **Positive Gershgorin stability everywhere ⇒ positive spectrum** (confirmed).
  ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : all_stable_implies_positive_spectrum -/
theorem all_stable_positive (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (hstab : ∀ i, 0 < A i i - ∑ j ∈ univ.erase i, |A i j|) (h : A.mulVec v = μ • v) : 0 < μ := by
  obtain ⟨i, hi⟩ := gershgorin A μ v hv h
  have := hstab i
  have := neg_abs_le (μ - A i i)
  linarith

open TDLean.Experiments.PLDDT in
/-- The leading `n × n` block of an integer `Spectral.v` matrix, over ℝ. -/
def block (D : Mat) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => (D i j : ℝ)

open TDLean.Experiments.PLDDT in
theorem radius_block (D : Mat) (i : Fin n) :
    ((radius D n i : ℤ) : ℝ) = ∑ j ∈ univ.erase i, |block D n i j| := by
  have h1 : ∑ j ∈ univ.erase i, |block D n i j| =
      ∑ j : Fin n, (if (i : ℕ) = j then (0 : ℝ) else |block D n i j|) := by
    rw [← Finset.sum_erase univ (a := i) (by simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg]
    intro hij
    exact (Finset.mem_erase.mp hj).1 (Fin.ext hij).symm
  rw [h1, radius, Int.cast_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((if (i : ℕ) = j then 0 else |D i j| : ℤ) : ℝ)) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [block]

open TDLean.Experiments.PLDDT in
/-- **The integer model certifies a positive spectrum**: if `Spectral.v`'s `stability` is
  positive at every residue `i < n`, every real eigenvalue of the operator's `n × n` block is
  positive. Absent in Coq, where the integer `stability` and the real `radius` are never
  related.
  ORACLE: experiments/plddt_spectral/coq/Gershgorin.v : all_stable_implies_positive_spectrum
  ORACLE: experiments/plddt_spectral/coq/Spectral.v : stability, gersh_radius -/
theorem stability_pos_spectrum (D : Mat) (hpos : ∀ i < n, 0 < stability D n i) (μ : ℝ)
    (v : Fin n → ℝ) (hv : v ≠ 0) (h : (block D n).mulVec v = μ • v) : 0 < μ := by
  refine all_stable_positive (block D n) μ v hv (fun i => ?_) h
  rw [← radius_block]
  have := hpos i i.2
  simp only [stability] at this
  have : (0 : ℝ) < ((D i i - radius D n i : ℤ) : ℝ) := by exact_mod_cast this
  simpa [block] using this

end TDLean.Experiments.Gershgorin
