/-
  TDLean.Spectral.AbelSummation

  ORACLE: spectral-theory/AbelSummation.v

  What the Rocq file proves (over the classical `Reals`). Three results:
  * `sum_f_R0_peel`: `Σ_{k≤n+1} f k = Σ_{k≤n} f k + f (n+1)` (definitional in Coq);
  * `abel_summation`: summation by parts with `A_n = Σ_{j≤n} a_j`,
      `Σ_{k≤M+1} a_k b_k = A_{M+1} b_{M+1} − Σ_{k≤M} A_k (b_{k+1} − b_k)`;
  * `abel_summation'`: the same with the correction sum named `abel_correction`.

  Transcription. Coq `sum_f_R0 f N` is the *inclusive* sum `Σ_{i=0}^{N} f i`, i.e.
  `∑ i ∈ range (N + 1), f i` (`sumR` below, with `sumR_eq` as its unfolding).

  mathlib identification. `abel_summation` is mathlib's `Finset.sum_range_by_parts` in the
  scalar case (`abel_summation_eq_mathlib` derives it from there, independently of the
  induction proof). It holds verbatim in any commutative ring (`abel_summation_comm_ring`),
  and is stated here over ℝ to match the Coq file.

  Findings. All three statements are correct and say what their names claim. The header's
  framing (Abel summation as "the elementary shadow" of Perron + residues) is commentary;
  nothing in the file mentions primes, ψ, or Λ. No `Admitted`.
-/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.AbelSummation

open Finset

/-- Coq's `sum_f_R0 f N = Σ_{i=0}^{N} f i` (inclusive upper bound). -/
def sumR {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) : R := ∑ i ∈ range (N + 1), f i

theorem sumR_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    sumR f N = ∑ i ∈ range (N + 1), f i := rfl

/-- ORACLE: spectral-theory/AbelSummation.v : sum_f_R0_peel.
    One-step peel of an inclusive finite sum. -/
theorem sum_f_R0_peel (f : ℕ → ℝ) (n : ℕ) : sumR f (n + 1) = sumR f n + f (n + 1) := by
  simp [sumR, sum_range_succ _ (n + 1)]

/-- Summation by parts in any commutative ring (the Coq statement, generalised). -/
theorem abel_summation_comm_ring {R : Type*} [CommRing R] (a b : ℕ → R) (M : ℕ) :
    sumR (fun k => a k * b k) (M + 1)
      = sumR a (M + 1) * b (M + 1) - sumR (fun k => sumR a k * (b (k + 1) - b k)) M := by
  induction M with
  | zero => simp [sumR, sum_range_succ]; ring
  | succ M ih =>
    have peel : ∀ (f : ℕ → R) (n : ℕ), sumR f (n + 1) = sumR f n + f (n + 1) := by
      intro f n; simp [sumR, sum_range_succ _ (n + 1)]
    rw [peel (fun k => a k * b k), ih, peel a (M + 1),
      peel (fun k => sumR a k * (b (k + 1) - b k)) M]
    ring

/-- ORACLE: spectral-theory/AbelSummation.v : abel_summation.
    `Σ_{k≤M+1} a_k b_k = A_{M+1} b_{M+1} − Σ_{k≤M} A_k (b_{k+1} − b_k)`, `A_n = Σ_{j≤n} a_j`. -/
theorem abel_summation (a b : ℕ → ℝ) (M : ℕ) :
    sumR (fun k => a k * b k) (M + 1)
      = sumR a (M + 1) * b (M + 1) - sumR (fun k => sumR a k * (b (k + 1) - b k)) M :=
  abel_summation_comm_ring a b M

/-- The same identity, derived instead from mathlib's `Finset.sum_range_by_parts`
    (with the roles `f = b`, `g = a`). This is the mathlib identification. -/
theorem abel_summation_eq_mathlib (a b : ℕ → ℝ) (M : ℕ) :
    sumR (fun k => a k * b k) (M + 1)
      = sumR a (M + 1) * b (M + 1) - sumR (fun k => sumR a k * (b (k + 1) - b k)) M := by
  have h := Finset.sum_range_by_parts b a (M + 2)
  simp only [smul_eq_mul] at h
  simp only [sumR]
  rw [show M + 1 + 1 = M + 2 by rfl, mul_comm (∑ i ∈ range (M + 2), a i)]
  have h2 : ∑ i ∈ range (M + 2), a i * b i = ∑ i ∈ range (M + 2), b i * a i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [h2, h]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Coq `abel_correction a b M = Σ_{k≤M} A_k (b_{k+1} − b_k)`. -/
def abel_correction (a b : ℕ → ℝ) (M : ℕ) : ℝ := sumR (fun k => sumR a k * (b (k + 1) - b k)) M

/-- ORACLE: spectral-theory/AbelSummation.v : abel_summation'.
    Summation by parts with the correction term named. -/
theorem abel_summation' (a b : ℕ → ℝ) (M : ℕ) :
    sumR (fun k => a k * b k) (M + 1) = sumR a (M + 1) * b (M + 1) - abel_correction a b M :=
  abel_summation a b M

end TDLean.Spectral.AbelSummation
