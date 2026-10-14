/-
  TDLean.Spectral.CAbelTail

  ORACLE: spectral-theory/CAbelTail.v

  What the Rocq file proves. Summation by parts with complex `u` and real weight `v`
  (`Cabel_parts`), extensionality and a shift identity for partial sums (`Cpsum_ext`,
  `Cpsum_shift_diff`), `‖z r‖ = ‖z‖ |r|` (`Cmod_mul_RtoC`), the bound
  `‖∑_{i ≤ j} (u (i+1) - u i) v i‖ ≤ 2 B v 0` when `‖u i‖ ≤ B` and `0 ≤ v (i+1) ≤ v i`
  (`Cabel_bound`), and the tail bound of Dirichlet's test with monotonicity required only
  from `M` on: if every partial sum of `a : ℕ → ℂ` has norm `≤ B` and `0 ≤ w (n+1) ≤ w n` for
  `n ≥ M`, then `‖S_{M+1+j} - S_M‖ ≤ 2 B w (M+1)` for `S_n = ∑_{k ≤ n} a k w k`
  (`Cabel_tail`).

  mathlib identification. `Cpsum f N = ∑ i ∈ range (N + 1), f i` (`CSeries.Cpsum_eq`),
  `Cmod = ‖·‖`, `RtoC r = (r : ℂ)`. `Cabel_parts` is the range form of
  `Finset.sum_range_by_parts`; the telescoping is `Finset.sum_range_sub'`; the shift is
  `Finset.sum_range_add`. Added: `Cabel_tail_cauchy`, Dirichlet's test (the tail bound with
  `w → 0` gives `CauchySeq` of the partial sums), the use the Rocq header describes.

  Findings. None: all true as stated. No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CSeries
import TDLean.Spectral.RAbelSum
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.CAbelTail

open Finset Filter Topology

/-- ORACLE: spectral-theory/CAbelTail.v : Cabel_parts. -/
theorem Cabel_parts (u : ℕ → ℂ) (v : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ range (j + 1), (u (i + 1) - u i) * (v i : ℂ)
      = u (j + 1) * (v (j + 1) : ℂ) - u 0 * (v 0 : ℂ)
        - ∑ i ∈ range (j + 1), u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ)) := by
  induction j with
  | zero => simp; ring
  | succ j ih =>
    rw [sum_range_succ (fun i => (u (i + 1) - u i) * (v i : ℂ)) (j + 1), ih,
      sum_range_succ (fun i => u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ))) (j + 1)]
    ring

/-- ORACLE: spectral-theory/CAbelTail.v : Cpsum_ext. -/
theorem Cpsum_ext (F G : ℕ → ℂ) (N : ℕ) (h : ∀ k, F k = G k) :
    ∑ i ∈ range (N + 1), F i = ∑ i ∈ range (N + 1), G i :=
  sum_congr rfl fun k _ => h k

/-- ORACLE: spectral-theory/CAbelTail.v : Cpsum_shift_diff.
`Cpsum c (M + S j)` is `∑ i ∈ range (M + 1 + (j + 1))`. -/
theorem Cpsum_shift_diff (c : ℕ → ℂ) (M j : ℕ) :
    ∑ i ∈ range (j + 1), c (M + (i + 1))
      = ∑ i ∈ range (M + 1 + (j + 1)), c i - ∑ i ∈ range (M + 1), c i := by
  rw [sum_range_add _ (M + 1) (j + 1), add_sub_cancel_left]
  exact sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]

/-- ORACLE: spectral-theory/CAbelTail.v : Cmod_mul_RtoC. -/
theorem Cmod_mul_RtoC (z : ℂ) (r : ℝ) : ‖z * (r : ℂ)‖ = ‖z‖ * |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- ORACLE: spectral-theory/CAbelTail.v : Cabel_bound. -/
theorem Cabel_bound (u : ℕ → ℂ) (v : ℕ → ℝ) (B : ℝ) (j : ℕ) (hB : ∀ i, ‖u i‖ ≤ B)
    (hv : ∀ i, 0 ≤ v (i + 1) ∧ v (i + 1) ≤ v i) :
    ‖∑ i ∈ range (j + 1), (u (i + 1) - u i) * (v i : ℂ)‖ ≤ 2 * B * v 0 := by
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    cases i with
    | zero => exact (hv 0).1.trans (hv 0).2
    | succ i => exact (hv i).1
  rw [Cabel_parts]
  have h1 : ‖u (j + 1) * (v (j + 1) : ℂ)‖ ≤ B * v (j + 1) := by
    rw [Cmod_mul_RtoC, abs_of_nonneg (hv0 _)]
    exact mul_le_mul_of_nonneg_right (hB _) (hv0 _)
  have h2 : ‖u 0 * (v 0 : ℂ)‖ ≤ B * v 0 := by
    rw [Cmod_mul_RtoC, abs_of_nonneg (hv0 _)]
    exact mul_le_mul_of_nonneg_right (hB _) (hv0 _)
  have h3 : ‖∑ i ∈ range (j + 1), u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ))‖
      ≤ B * (v 0 - v (j + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (j + 1), ‖u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ))‖
        ≤ ∑ i ∈ range (j + 1), B * (v i - v (i + 1)) := by
          refine sum_le_sum fun i _ => ?_
          rw [← Complex.ofReal_sub, Cmod_mul_RtoC, abs_of_nonpos (by linarith [hv i]),
            neg_sub]
          exact mul_le_mul_of_nonneg_right (hB _) (by linarith [hv i])
      _ = B * (v 0 - v (j + 1)) := by rw [← mul_sum, sum_range_sub']
  calc _ ≤ ‖u (j + 1) * (v (j + 1) : ℂ) - u 0 * (v 0 : ℂ)‖
        + ‖∑ i ∈ range (j + 1), u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ))‖ := norm_sub_le _ _
    _ ≤ ‖u (j + 1) * (v (j + 1) : ℂ)‖ + ‖u 0 * (v 0 : ℂ)‖
        + ‖∑ i ∈ range (j + 1), u (i + 1) * ((v (i + 1) : ℂ) - (v i : ℂ))‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ 2 * B * v 0 := by linarith

/-- ORACLE: spectral-theory/CAbelTail.v : Cabel_tail.
Partial sums written `∑ k ∈ range (n + 1)` (`CSeries.Cpsum_eq`); monotonicity of `w` only
from `M` on. -/
theorem Cabel_tail (a : ℕ → ℂ) (w : ℕ → ℝ) (B : ℝ) (M j : ℕ)
    (hB : ∀ n, ‖∑ i ∈ range (n + 1), a i‖ ≤ B)
    (hw : ∀ n, M ≤ n → 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) :
    ‖∑ k ∈ range (M + 1 + (j + 1)), a k * (w k : ℂ)
        - ∑ k ∈ range (M + 1), a k * (w k : ℂ)‖ ≤ 2 * B * w (M + 1) := by
  rw [← Cpsum_shift_diff (fun k => a k * (w k : ℂ)) M j]
  set u : ℕ → ℂ := fun i => ∑ k ∈ range (M + i + 1), a k
  set v : ℕ → ℝ := fun i => w (M + (i + 1))
  have heq : ∑ i ∈ range (j + 1), a (M + (i + 1)) * (w (M + (i + 1)) : ℂ)
      = ∑ i ∈ range (j + 1), (u (i + 1) - u i) * (v i : ℂ) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [u, v]
    rw [show M + (i + 1) + 1 = M + i + 1 + 1 by omega, sum_range_succ _ (M + i + 1),
      show M + i + 1 = M + (i + 1) by omega]
    ring
  rw [heq]
  have := Cabel_bound u v B j (fun i => hB _) (fun i => by
    simp only [v, show M + (i + 1 + 1) = M + (i + 1) + 1 by omega]
    exact hw _ (by omega))
  simpa [v] using this

/-- Dirichlet's test (complex coefficients, real weight eventually decreasing to `0`):
the partial sums `∑_{k ≤ n} a k w k` form a Cauchy sequence. -/
theorem Cabel_tail_cauchy (a : ℕ → ℂ) (w : ℕ → ℝ) (B : ℝ) (M : ℕ)
    (hB : ∀ n, ‖∑ i ∈ range (n + 1), a i‖ ≤ B)
    (hw : ∀ n, M ≤ n → 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    CauchySeq (fun n => ∑ k ∈ range (n + 1), a k * (w k : ℂ)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlim : Tendsto (fun n => 2 * B * w (n + 1)) atTop (𝓝 0) := by
    simpa using ((hw0.comp (tendsto_add_atTop_nat 1)).const_mul (2 * B))
  obtain ⟨N0, hN0⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max N0 M, fun n hn => ?_⟩
  rw [dist_eq_norm]
  rcases Nat.eq_or_lt_of_le hn with h | hlt
  · rw [← h]; simpa using hε
  · obtain ⟨j, rfl⟩ : ∃ j, n = max N0 M + 1 + (j + 1) - 1 := ⟨n - max N0 M - 1, by omega⟩
    have key := Cabel_tail a w B (max N0 M) j hB (fun k hk => hw k (le_of_max_le_right hk))
    rw [show max N0 M + 1 + (j + 1) - 1 + 1 = max N0 M + 1 + (j + 1) by omega]
    exact key.trans_lt (hN0 _ (le_max_left _ _))

end TDLean.Spectral.CAbelTail
