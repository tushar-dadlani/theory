/-
  TDLean.Spectral.RAbelSum

  ORACLE: spectral-theory/RAbelSum.v

  What is proved. With Coq's `sum_f_R0 f j = f 0 + … + f j` transcribed as `sum_f_R0`
  (agreement: `sum_f_R0_eq`, `= ∑ i ∈ range (j+1), f i`):
    * `abel_parts`: summation by parts
      `Σ_{i≤j} (u_{i+1} − u_i) v_i = u_{j+1} v_{j+1} − u_0 v_0 − Σ_{i≤j} u_{i+1}(v_{i+1} − v_i)`;
    * `sum_tel_down_R`: `Σ_{i≤N} (v_i − v_{i+1}) = v_0 − v_{N+1}`;
    * `sum_shift_diff`: `Σ_{i≤j} c_{M+1+i} = S_{M+1+j} − S_M`;
    * `abel_bound`: if `|u_i| ≤ B` and `0 ≤ v_{i+1} ≤ v_i`, then
      `|Σ_{i≤j} (u_{i+1} − u_i) v_i| ≤ 2 B v_0`;
    * `abel_tail`: if every partial sum of `a` is bounded by `B` and `w` is nonnegative and
      nonincreasing (from index 1), then `|S_{M+1+j} − S_M| ≤ 2 B w_{M+1}` for
      `S_n = Σ_{k≤n} a_k w_k`, uniformly in `j`.

  Mathlib identification. `abel_parts` is the `Finset.range` form of Abel summation;
  mathlib's version is `Finset.sum_range_by_parts`; `sum_tel_down_R` is
  `Finset.sum_range_sub'`, used in the proof. `abel_tail_cauchy` turns the uniform tail
  bound into convergence (`CauchySeq`) when additionally `w → 0`, the use the Coq header
  advertises (Dirichlet's test).

  Findings. All true as stated. Note the hypothesis on `w` in `abel_tail` is
  `0 ≤ w (n+1) ≤ w n` for all `n`, so `w 0` itself may be negative; harmless.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Ring.Lemmas

namespace TDLean.Spectral.RAbelSum

open Finset Filter Topology

/-- Coq's `sum_f_R0`. -/
def sum_f_R0 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j + 1 => sum_f_R0 f j + f (j + 1)

theorem sum_f_R0_eq (f : ℕ → ℝ) (j : ℕ) : sum_f_R0 f j = ∑ i ∈ range (j + 1), f i := by
  induction j with
  | zero => simp [sum_f_R0]
  | succ j ih => rw [sum_f_R0, ih, sum_range_succ _ (j + 1)]

/-- ORACLE: spectral-theory/RAbelSum.v : abel_parts. -/
theorem abel_parts (u v : ℕ → ℝ) (j : ℕ) :
    sum_f_R0 (fun i => (u (i + 1) - u i) * v i) j
      = u (j + 1) * v (j + 1) - u 0 * v 0
        - sum_f_R0 (fun i => u (i + 1) * (v (i + 1) - v i)) j := by
  induction j with
  | zero => simp [sum_f_R0]; ring
  | succ j ih => simp only [sum_f_R0] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/RAbelSum.v : sum_tel_down_R. -/
theorem sum_tel_down_R (v : ℕ → ℝ) (N : ℕ) :
    sum_f_R0 (fun i => v i - v (i + 1)) N = v 0 - v (N + 1) := by
  rw [sum_f_R0_eq, Finset.sum_range_sub']

/-- ORACLE: spectral-theory/RAbelSum.v : sum_shift_diff. -/
theorem sum_shift_diff (c : ℕ → ℝ) (M j : ℕ) :
    sum_f_R0 (fun i => c (M + (i + 1))) j = sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M := by
  induction j with
  | zero => simp [sum_f_R0]
  | succ j ih =>
    rw [sum_f_R0.eq_2, ih, show M + (j + 1 + 1) = M + (j + 1) + 1 by omega, sum_f_R0.eq_2]
    ring

theorem sum_f_R0_abs_le (f g : ℕ → ℝ) (j : ℕ) (h : ∀ i, |f i| ≤ g i) :
    |sum_f_R0 f j| ≤ sum_f_R0 g j := by
  rw [sum_f_R0_eq, sum_f_R0_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

/-- ORACLE: spectral-theory/RAbelSum.v : abel_bound. -/
theorem abel_bound (u v : ℕ → ℝ) (B : ℝ) (j : ℕ) (hB : ∀ i, |u i| ≤ B)
    (hv : ∀ i, 0 ≤ v (i + 1) ∧ v (i + 1) ≤ v i) :
    |sum_f_R0 (fun i => (u (i + 1) - u i) * v i) j| ≤ 2 * B * v 0 := by
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i; cases i with
    | zero => exact (hv 0).1.trans (hv 0).2
    | succ i => exact (hv i).1
  rw [abel_parts]
  have h1 : |u (j + 1) * v (j + 1)| ≤ B * v (j + 1) := by
    rw [abs_mul, abs_of_nonneg (hv0 _)]; exact mul_le_mul_of_nonneg_right (hB _) (hv0 _)
  have h2 : |u 0 * v 0| ≤ B * v 0 := by
    rw [abs_mul, abs_of_nonneg (hv0 _)]; exact mul_le_mul_of_nonneg_right (hB _) (hv0 _)
  have h3 : |sum_f_R0 (fun i => u (i + 1) * (v (i + 1) - v i)) j| ≤ B * (v 0 - v (j + 1)) := by
    refine (sum_f_R0_abs_le _ (fun i => B * (v i - v (i + 1))) j fun i => ?_).trans ?_
    · have hd : 0 ≤ v i - v (i + 1) := by linarith [(hv i).2]
      rw [abs_mul, abs_of_nonpos (a := v (i + 1) - v i) (by linarith)]
      have := mul_le_mul_of_nonneg_right (hB (i + 1)) hd
      simp only
      linarith
    · have : sum_f_R0 (fun i => B * (v i - v (i + 1))) j
          = B * sum_f_R0 (fun i => v i - v (i + 1)) j := by
        rw [sum_f_R0_eq, sum_f_R0_eq, Finset.mul_sum]
      rw [this, sum_tel_down_R]
  have htri := abs_sub (u (j + 1) * v (j + 1) - u 0 * v 0)
    (sum_f_R0 (fun i => u (i + 1) * (v (i + 1) - v i)) j)
  have htri2 := abs_sub (u (j + 1) * v (j + 1)) (u 0 * v 0)
  linarith

/-- ORACLE: spectral-theory/RAbelSum.v : abel_tail.
  Uniform tail bound `|S_{M+1+j} − S_M| ≤ 2 B w_{M+1}`. -/
theorem abel_tail (a w : ℕ → ℝ) (B : ℝ) (M j : ℕ) (hB : ∀ n, |sum_f_R0 a n| ≤ B)
    (hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) :
    |sum_f_R0 (fun k => a k * w k) (M + (j + 1)) - sum_f_R0 (fun k => a k * w k) M|
      ≤ 2 * B * w (M + 1) := by
  rw [← sum_shift_diff (fun k => a k * w k) M j]
  set u : ℕ → ℝ := fun i => sum_f_R0 a (M + i)
  set v : ℕ → ℝ := fun i => w (M + (i + 1))
  have heq : sum_f_R0 (fun i => a (M + (i + 1)) * w (M + (i + 1))) j
      = sum_f_R0 (fun i => (u (i + 1) - u i) * v i) j := by
    congr 1; funext i
    change a (M + (i + 1)) * w (M + (i + 1))
      = (sum_f_R0 a (M + (i + 1)) - sum_f_R0 a (M + i)) * w (M + (i + 1))
    rw [show M + (i + 1) = M + i + 1 by omega, sum_f_R0.eq_2]; ring
  rw [heq]
  have := abel_bound u v B j (fun i => hB _) (fun i => by
    simp only [v, show M + (i + 1 + 1) = M + (i + 1) + 1 by omega]; exact hw _)
  simpa [v] using this

/-- Dirichlet's test, the use the Coq header advertises: bounded partial sums of `a`
  and `w ↓ 0` make `S_n = Σ_{k≤n} a_k w_k` Cauchy. -/
theorem abel_tail_cauchy (a w : ℕ → ℝ) (B : ℝ) (hB : ∀ n, |sum_f_R0 a n| ≤ B)
    (hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    CauchySeq (fun n => sum_f_R0 (fun k => a k * w k) n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hlim : Tendsto (fun n => 2 * B * w (n + 1)) atTop (𝓝 0) := by
    simpa using ((hw0.comp (tendsto_add_atTop_nat 1)).const_mul (2 * B))
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · simpa using hε
  · obtain ⟨j, rfl⟩ : ∃ j, n = N + (j + 1) := ⟨n - N - 1, by omega⟩
    exact (abel_tail a w B N j hB hw).trans_lt (hN N le_rfl)

end TDLean.Spectral.RAbelSum
