/-
  TDLean.AIML.ComputerBalanced -- the arithmetic of `ai-ml/BalancedComputer.v`: the
  involution `t ↦ 1 - t` of `[0, 1]` and its unique fixed point `1/2`.

  ORACLE: ai-ml/BalancedComputer.v

  WHAT THE ROCQ FILE DOES. It defines `self_dual t := 1 - t`, a "computer" as a time
  fraction `t ∈ [0,1]` with space fraction `1 - t`, and *defines* `RH_map`, `PNP_map`,
  `Poincare_map` all to be `self_dual`; "the P=NP condition" is `PNP_map t = t`. The cost
  model is `total_cost n := n + 1`. No Axiom, Parameter or Admitted.

  FINDINGS.
  * The real content is `t ↦ 1 - t` being an involution of `[0,1]` with unique fixed point
    `1/2` (`self_dual_involution`, `self_dual_unique_fixed_point`, ...): confirmed.
  * The RH / P=NP / Poincaré statements (`three_problems_same_map`, `RH_PNP_same_condition`,
    `all_three_coincide`, `balanced_at_PNP`, `balanced_finds_RH_linearly`, ...) are about
    three names bound to the same function `1 - t`; they carry no information about the
    Riemann hypothesis, P vs NP or the Poincaré conjecture (the file says so in its
    HONESTY notes). Not ported beyond the arithmetic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace TDLean.AIML.ComputerBalanced

/-- `self_dual t := 1 - t`. -/
def selfDual (t : ℝ) : ℝ := 1 - t

/-- ORACLE: ai-ml/BalancedComputer.v : self_dual_involution -/
theorem self_dual_involution (t : ℝ) : selfDual (selfDual t) = t := by simp [selfDual]

/-- ORACLE: ai-ml/BalancedComputer.v : self_dual_in_01, space_fraction_in_01 -/
theorem self_dual_in_01 (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) : 0 ≤ selfDual t ∧ selfDual t ≤ 1 := by
  unfold selfDual; constructor <;> linarith [h.1, h.2]

/-- ORACLE: ai-ml/BalancedComputer.v : self_dual_unique_fixed_point,
  three_problems_same_fixed_point, PNP_fixed_point_is_half, balanced_unique,
  balanced_is_self_dual_fixed_point, midpoint_is_fixed_point, verification_is_constant,
  balanced_time_equals_space -/
theorem self_dual_unique_fixed_point (t : ℝ) : selfDual t = t ↔ t = 1 / 2 := by
  unfold selfDual; constructor <;> intro h <;> linarith

/-- The endpoints are swapped and are not fixed.
  ORACLE: ai-ml/BalancedComputer.v : boundary_computers_are_dual, PNP_not_at_boundary -/
theorem boundary_dual : selfDual 0 = 1 ∧ selfDual 1 = 0 ∧ selfDual 0 ≠ 0 ∧ selfDual 1 ≠ 1 := by
  unfold selfDual; norm_num

/-- ORACLE: ai-ml/BalancedComputer.v : resource_duality -/
theorem resource_duality (t : ℝ) : t + selfDual t = 1 := by unfold selfDual; linarith

/-- `n + 1 ≤ c * n + c` with `c = 1`.
  ORACLE: ai-ml/BalancedComputer.v : total_cost_is_linear, find_cost_equals_total -/
theorem total_cost_is_linear : ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, n + 1 ≤ c * n + c :=
  ⟨1, one_pos, fun n => by omega⟩

end TDLean.AIML.ComputerBalanced
