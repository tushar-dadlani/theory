/-
  TDLean.Spectral.CAbelSummation

  ORACLE: spectral-theory/CAbelSummation.v

  What the Rocq file proves. Summation by parts with complex coefficients: for `a c : ℕ → ℂ`,
  `∑_{k ≤ M+1} a k c k = A (M+1) c (M+1) - ∑_{k ≤ M} A k (c (k+1) - c k)`, where
  `A n = ∑_{i ≤ n} a i` (`Cabel_summation`), and the same with the correction sum named
  (`Cabel_summation'`).

  mathlib identification. `Cpsum a N = ∑ i ∈ range (N + 1), a i` (`CSeries.Cpsum_eq`), so the
  statement is over `Finset.range` sums in `ℂ`. It is the special case of mathlib's
  `Finset.sum_range_by_parts` (stated there for modules over rings); we prove it by the same
  telescoping induction as Rocq and also derive it from mathlib's form (`Cabel_summation_mathlib`).

  Findings. None: the identity holds for all `a c`, over any commutative ring.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CSeries
import Mathlib.Algebra.BigOperators.Module

namespace TDLean.Spectral.CAbelSummation

open Finset

/-- ORACLE: spectral-theory/CAbelSummation.v : Cabel_summation.
`Cpsum f N` is written `∑ i ∈ range (N + 1), f i` (`CSeries.Cpsum_eq`). -/
theorem Cabel_summation (a c : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 2), a k * c k
      = (∑ i ∈ range (M + 2), a i) * c (M + 1)
        - ∑ k ∈ range (M + 1), (∑ i ∈ range (k + 1), a i) * (c (k + 1) - c k) := by
  induction M with
  | zero => simp [sum_range_succ]; ring
  | succ M ih =>
    have h1 := sum_range_succ (fun k => a k * c k) (M + 2)
    have h2 := sum_range_succ a (M + 2)
    have h3 := sum_range_succ
      (fun k => (∑ i ∈ range (k + 1), a i) * (c (k + 1) - c k)) (M + 1)
    simp only at h1 h2 h3
    rw [h1, h2, h3, ih]
    ring

/-- The correction term of summation by parts. -/
noncomputable def Cabel_correction (a c : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ k ∈ range (M + 1), (∑ i ∈ range (k + 1), a i) * (c (k + 1) - c k)

/-- ORACLE: spectral-theory/CAbelSummation.v : Cabel_summation'. -/
theorem Cabel_summation' (a c : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 2), a k * c k
      = (∑ i ∈ range (M + 2), a i) * c (M + 1) - Cabel_correction a c M :=
  Cabel_summation a c M

/-- The Rocq statement, literally over `CSeries.Cpsum`. -/
theorem Cabel_summation_Cpsum (a c : ℕ → ℂ) (M : ℕ) :
    CSeries.Cpsum (fun k => a k * c k) (M + 1)
      = CSeries.Cpsum a (M + 1) * c (M + 1)
        - CSeries.Cpsum (fun k => CSeries.Cpsum a k * (c (k + 1) - c k)) M := by
  simp only [CSeries.Cpsum_eq]
  exact Cabel_summation a c M

/-- Agreement with mathlib's `Finset.sum_range_by_parts` (with `n = M + 2`). -/
theorem Cabel_summation_mathlib (a c : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 2), c k * a k
      = c (M + 1) * ∑ i ∈ range (M + 2), a i
        - ∑ k ∈ range (M + 1), (c (k + 1) - c k) * ∑ i ∈ range (k + 1), a i := by
  simpa using Finset.sum_range_by_parts c a (M + 2)

end TDLean.Spectral.CAbelSummation
