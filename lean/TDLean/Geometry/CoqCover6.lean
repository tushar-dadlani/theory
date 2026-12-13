/-
  TDLean.Geometry.CoqCover6 -- the unnamed results of `geometry-metric/Manifold.v` and
  `geometry-metric/set_metric.v` (phase 2 of the Coq migration).

  * `Manifold.v`: the twelve rational comparisons that build its four "charts"
    (`0 < 1/4 < 1/3 < 1/2 < 1`) are one TABLE theorem. The rest is not ported: the
    "transition map" and "cocycle condition" are `d = d`, the two zone lemmas restate the
    definitions of `in_effect_zone` / `in_cause_zone` (`packages/GHS/Triple.v`), and
    `observer_is_coordinate` is the literal `ms_dim tower_manifold = 1`. The file's one real
    statement, `Axiom tower_covers`, is proved in `Geometry.SymbolTables.tower_covers` (the
    charts are disjoint, so this is a partition, not an atlas).
  * `set_metric.v`: the logarithmic "field metric" `|log_{3/2} x − log_{3/2} y|`, in the
    definitions of `Geometry.SetMetric`; the numeric lemmas and the Fermat-number lemmas are
    ported (`fermat_real n = 2^(2^n) + 1`, with the file's `exp2 n = 2^n`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Geometry.SetMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TDLean.Geometry.CoqCover6

/-! ### `Manifold.v` -/

/-- The chart-bound lemmas of `Manifold.v` (rational literals).
  ORACLE: geometry-metric/Manifold.v : zero_le_zero quarter_pos zero_lt_quarter quarter_le third_pos' quarter_lt_third third_le half_pos' third_lt_half half_le one_pos' half_lt_one -/
theorem manifold_chart_bounds :
    (0 : ℚ) ≤ 0 ∧ (0 : ℚ) < 1 / 4 ∧ (0 : ℚ) ≤ 1 / 4 ∧ (0 : ℚ) < 1 / 3 ∧ (1 / 4 : ℚ) < 1 / 3 ∧
    (0 : ℚ) ≤ 1 / 3 ∧ (0 : ℚ) < 1 / 2 ∧ (1 / 3 : ℚ) < 1 / 2 ∧ (0 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) < 1 ∧
    (1 / 2 : ℚ) < 1 := by
  norm_num

/-! ### `set_metric.v` -/

open Real TDLean.Geometry.SetMetric

/-- `set_metric.v : metric_base`. -/
noncomputable def metricBase : ℝ := 3 / 2

/-- ORACLE: geometry-metric/set_metric.v : metric_base_gt_1 metric_is_perfect_fifth -/
theorem metric_base_gt_1 : metricBase > 1 ∧ metricBase = 3 / 2 := by
  refine ⟨?_, rfl⟩; unfold metricBase; norm_num

/-- ORACLE: geometry-metric/set_metric.v : metric_unit_positive -/
theorem metric_unit_positive : 0 < metricUnit := metricUnit_pos

/-- ORACLE: geometry-metric/set_metric.v : metric_unit_is_information_distance -/
theorem metric_unit_is_information_distance : metricUnit = log 3 - log 2 := by
  unfold metricUnit; rw [log_div] <;> norm_num

/-- ORACLE: geometry-metric/set_metric.v : log32_pos1 -/
theorem log32_pos1 : log32 1 = 0 := by simp [log32]

/-- ORACLE: geometry-metric/set_metric.v : log32_pos5_positive -/
theorem log32_pos5_positive : 0 < log32 5 :=
  div_pos (log_pos (by norm_num)) metricUnit_pos

/-- ORACLE: geometry-metric/set_metric.v : diagonal_distance_eq -/
theorem diagonal_distance_eq : fieldMetric 1 5 = log32 5 := by
  unfold fieldMetric
  rw [log32_pos1, zero_sub, abs_neg, abs_of_pos log32_pos5_positive]

/-- ORACLE: geometry-metric/set_metric.v : diagonal_positive_diameter -/
theorem diagonal_positive_diameter : 0 < fieldMetric 1 5 := by
  rw [diagonal_distance_eq]; exact log32_pos5_positive

/-- `set_metric.v : exp2` (`= 2 ^ n`). -/
def exp2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * exp2 k

/-- ORACLE: geometry-metric/set_metric.v : exp2_pos exp2_pos_nat -/
theorem exp2_pos (n : ℕ) : 0 < exp2 n := by
  induction n with
  | zero => decide
  | succ k ih => simp only [exp2]; omega

/-- ORACLE: geometry-metric/set_metric.v : pow2_exp2_pos -/
theorem pow2_exp2_pos (n : ℕ) : 0 < 2 ^ exp2 n := Nat.two_pow_pos _

/-- `set_metric.v : fermat_real`. -/
noncomputable def fermatReal' (n : ℕ) : ℝ := ((2 ^ exp2 n : ℕ) : ℝ) + 1

/-- ORACLE: geometry-metric/set_metric.v : fermat_gt_1 -/
theorem fermat_gt_1 (n : ℕ) : 1 < fermatReal' n := by
  have : (0 : ℝ) < ((2 ^ exp2 n : ℕ) : ℝ) := by exact_mod_cast pow2_exp2_pos n
  unfold fermatReal'; linarith

/-- ORACLE: geometry-metric/set_metric.v : fermat_pos -/
theorem fermat_pos (n : ℕ) : 0 < fermatReal' n := lt_trans one_pos (fermat_gt_1 n)

/-- ORACLE: geometry-metric/set_metric.v : fermat_log32_pos -/
theorem fermat_log32_pos (n : ℕ) : 0 < log32 (fermatReal' n) :=
  div_pos (log_pos (fermat_gt_1 n)) metricUnit_pos

/-- ORACLE: geometry-metric/set_metric.v : fermat_real_increasing -/
theorem fermat_real_increasing (n : ℕ) : fermatReal' n < fermatReal' (n + 1) := by
  have h : 2 ^ exp2 n < 2 ^ exp2 (n + 1) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    have := exp2_pos n
    simp only [exp2]; omega
  have : ((2 ^ exp2 n : ℕ) : ℝ) < ((2 ^ exp2 (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
  unfold fermatReal'; linarith

/-- ORACLE: geometry-metric/set_metric.v : fermat_distance_increasing -/
theorem fermat_distance_increasing (n : ℕ) : log32 (fermatReal' n) < log32 (fermatReal' (n + 1)) :=
  div_lt_div_of_pos_right (log_lt_log (fermat_pos n) (fermat_real_increasing n)) metricUnit_pos

end TDLean.Geometry.CoqCover6
