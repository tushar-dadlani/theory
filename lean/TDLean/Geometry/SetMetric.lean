/-
  TDLean.Geometry.SetMetric -- `set_metric.v`: the log-ratio distance, a metric on `(0, ∞)` only.

  ORACLE: geometry-metric/set_metric.v (log32, field_metric, field_metric_sym, field_metric_self,
          field_metric_triangle, fermat_distance_unbounded, pythagorean_comma_log)

  `field_metric x y = |log x − log y| / log(3/2)`, the only genuine distance function in
  `geometry-metric/`. Rocq proves symmetry, `d(x, x) = 0` and the triangle inequality (confirmed
  below) but never identity of indiscernibles, and on ℝ it fails: `d(1, 0) = 0` (the logarithm is
  `0` at `0`, in Rocq's `ln` and in mathlib's `Real.log` alike). **Corrected**: on `(0, ∞)` it is a
  metric, isometric to ℝ via `logb (3/2)` (`fieldMetric_eq_dist`, `eq_of_fieldMetric_eq_zero`).

  Both Admitted lemmas of the file are true and proved here: `fermat_distance_unbounded` (the
  summary lists it as proved) and `pythagorean_comma_log`. The banner's "doubly exponential"
  recession is singly exponential in distance: `log_{3/2} F_n ≈ 1.71 · 2ⁿ`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Geometry.SetMetric

open Real

/-- ORACLE: set_metric.v : metric_unit. -/
noncomputable def metricUnit : ℝ := log (3 / 2)

theorem metricUnit_pos : 0 < metricUnit := log_pos (by norm_num)

/-- ORACLE: set_metric.v : log32. -/
noncomputable def log32 (x : ℝ) : ℝ := log x / metricUnit

/-- ORACLE: set_metric.v : field_metric. -/
noncomputable def fieldMetric (x y : ℝ) : ℝ := |log32 x - log32 y|

/-- ORACLE: set_metric.v : field_metric_sym. -/
theorem field_metric_sym (x y : ℝ) : fieldMetric x y = fieldMetric y x := abs_sub_comm _ _

/-- ORACLE: set_metric.v : field_metric_self. -/
theorem field_metric_self (x : ℝ) : fieldMetric x x = 0 := by simp [fieldMetric]

/-- ORACLE: set_metric.v : field_metric_triangle. -/
theorem field_metric_triangle (x y z : ℝ) : fieldMetric x z ≤ fieldMetric x y + fieldMetric y z :=
  abs_sub_le _ _ _

/-- **Not a metric on ℝ**: `d(1, 0) = 0` although `1 ≠ 0` (absent in Rocq, which never states
  identity of indiscernibles). -/
theorem fieldMetric_not_metric : fieldMetric 1 0 = 0 ∧ (1 : ℝ) ≠ 0 := by
  simp [fieldMetric, log32]

/-- `log32` is `logb (3/2)`. -/
theorem log32_eq_logb (x : ℝ) : log32 x = logb (3 / 2) x := rfl

/-- On the reals, the field metric is the usual distance of the base-`3/2` logarithms. -/
theorem fieldMetric_eq_dist (x y : ℝ) : fieldMetric x y = dist (logb (3 / 2) x) (logb (3 / 2) y) :=
  (Real.dist_eq _ _).symm

/-- **The corrected statement**: on `(0, ∞)`, `d(x, y) = 0 → x = y`; with
  `field_metric_sym`/`field_metric_triangle`, `fieldMetric` is a metric on the positive reals
  (isometric to ℝ through `logb (3/2)`, `fieldMetric_eq_dist`). -/
theorem eq_of_fieldMetric_eq_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : fieldMetric x y = 0) :
    x = y := by
  rw [fieldMetric, abs_eq_zero, sub_eq_zero, log32, log32,
    div_left_inj' metricUnit_pos.ne'] at h
  exact log_injOn_pos hx hy h

/-- ORACLE: set_metric.v : fermat_real -- `F_n = 2^(2^n) + 1`. -/
noncomputable def fermatReal (n : ℕ) : ℝ := 2 ^ (2 ^ n) + 1

/-- ORACLE: set_metric.v : fermat_distance_unbounded -- Admitted there; proved. -/
theorem fermat_distance_unbounded (M : ℝ) : ∃ N : ℕ, M < log32 (fermatReal N) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M * metricUnit / log 2)
  refine ⟨N, ?_⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hle : log (2 ^ (2 ^ N : ℕ) : ℝ) ≤ log (fermatReal N) :=
    log_le_log (by positivity) (by simp [fermatReal])
  rw [log_pow] at hle
  rw [log32, lt_div_iff₀ metricUnit_pos]
  have h1 : M * metricUnit < N * log 2 := by
    rwa [div_lt_iff₀ hl2] at hN
  have h2 : (N : ℝ) * log 2 ≤ ((2 ^ N : ℕ) : ℝ) * log 2 := by
    apply mul_le_mul_of_nonneg_right _ hl2.le; push_cast; exact hN2
  linarith

/-- ORACLE: set_metric.v : pythagorean_comma_log -- Admitted there; proved. -/
theorem pythagorean_comma_log :
    log ((3 / 2 : ℝ) ^ 12 / 2 ^ 7) = 12 * log (3 / 2) - 7 * log 2 := by
  rw [log_div (by positivity) (by positivity), log_pow, log_pow]; push_cast; ring

end TDLean.Geometry.SetMetric
