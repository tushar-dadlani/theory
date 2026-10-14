/-
  TDLean.Spectral.LandauerBoundL

  ORACLE: spectral-theory/LandauerBoundL.v

  What the Rocq file proves. Over `Q`, with section variables `k T L : Q` and hypotheses
  `0 < k`, `0 < T`, `0 < L`, it defines `landauer_min dS := k * T * dS` and proves:
  `landauer_min L = k*T*L` (`erase_bit_heat`, definitional), additivity
  (`landauer_additive`), `0 < k*T` (`HkT`), monotonicity (`landauer_monotone`),
  `0 < k*T*L` (`landauer_cost_positive`), the "second-law" inequality
  (`landauer_inequality`, a restatement of its hypothesis after unfolding), and the
  conjunction `landauer_L`. Everything is ported over `ℚ`, as the Rocq file is.

  mathlib identifications.
  * `landauerLinear k T : ℚ →ₗ[ℚ] ℚ` is `(k*T) • LinearMap.id`, and
    `landauerLinear_apply` identifies its underlying function with `landauer_min k T`;
    `landauer_additive` is `map_add` of that linear map.
  * `landauerOrderEmbedding` bundles `landauer_min k T` as an order embedding `ℚ ↪o ℚ`
    when `0 < k*T` (strict monotonicity is what `landauer_monotone` half-states).

  Findings.
  * `erase_bit_heat` and `landauer_inequality` are definitional unfoldings (the hypothesis
    of `landauer_inequality` *is* its conclusion after unfolding `landauer_min`); they use
    none of the positivity hypotheses. `landauer_additive` uses none either. Only
    `landauer_monotone` and `landauer_cost_positive` use `0 < k`, `0 < T` (and `0 < L`).
    Each Lean statement takes exactly the hypotheses its Rocq proof uses.
  * The Rocq file is over `Q`, not constructive reals: LEDGER §2 groups it with the `CReal`
    results. Rocq's `Print Assumptions landauer_L` is "Closed under the global context",
    which is strictly stronger than the Lean port: every Lean result here — even
    `erase_bit_heat`, proved by `rfl` — reports the standard three axioms
    `[propext, Classical.choice, Quot.sound]` (tier L1), inherited from mathlib's `ℚ`
    field/order instances.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.LandauerBoundL

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_min. Minimum heat `k T dS`. -/
def landauer_min (k T dS : ℚ) : ℚ := k * T * dS

/-- ORACLE: spectral-theory/LandauerBoundL.v : erase_bit_heat. Definitional. -/
theorem erase_bit_heat (k T L : ℚ) : landauer_min k T L = k * T * L := rfl

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_additive. -/
theorem landauer_additive (k T a b : ℚ) :
    landauer_min k T (a + b) = landauer_min k T a + landauer_min k T b := by
  unfold landauer_min; ring

/-- ORACLE: spectral-theory/LandauerBoundL.v : HkT. -/
theorem HkT (k T : ℚ) (Hk : 0 < k) (HT : 0 < T) : 0 < k * T := mul_pos Hk HT

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_monotone. -/
theorem landauer_monotone (k T : ℚ) (Hk : 0 < k) (HT : 0 < T) (a b : ℚ) (hab : a ≤ b) :
    landauer_min k T a ≤ landauer_min k T b := by
  unfold landauer_min
  exact mul_le_mul_of_nonneg_left hab (HkT k T Hk HT).le

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_cost_positive. -/
theorem landauer_cost_positive (k T L : ℚ) (Hk : 0 < k) (HT : 0 < T) (HL : 0 < L) :
    0 < k * T * L := by positivity

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_inequality. A restatement of the
  hypothesis after unfolding `landauer_min`; no positivity is used. -/
theorem landauer_inequality (k T L Qh : ℚ) (H : Qh ≥ landauer_min k T L) :
    Qh ≥ k * T * L := H

/-- ORACLE: spectral-theory/LandauerBoundL.v : landauer_L. The conjunction of the five
  results above, under the section hypotheses `0 < k`, `0 < T`, `0 < L`. -/
theorem landauer_L (k T L : ℚ) (Hk : 0 < k) (HT : 0 < T) (HL : 0 < L) :
    landauer_min k T L = k * T * L
    ∧ (∀ a b, landauer_min k T (a + b) = landauer_min k T a + landauer_min k T b)
    ∧ (∀ a b, a ≤ b → landauer_min k T a ≤ landauer_min k T b)
    ∧ 0 < k * T * L
    ∧ (∀ Qh, Qh ≥ landauer_min k T L → Qh ≥ k * T * L) :=
  ⟨erase_bit_heat k T L, landauer_additive k T, landauer_monotone k T Hk HT,
    landauer_cost_positive k T L Hk HT HL, landauer_inequality k T L⟩

/-- Non-vacuity of `landauer_L`: the section hypotheses are satisfiable (`k = T = L = 1`). -/
theorem landauer_L_nonvacuous :
    ∃ k T L : ℚ, 0 < k ∧ 0 < T ∧ 0 < L ∧ landauer_min k T L = 1 :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, by norm_num [landauer_min]⟩

/-! ## mathlib identifications -/

/-- `landauer_min k T` bundled as a `ℚ`-linear map: `(k*T) • id`. -/
def landauerLinear (k T : ℚ) : ℚ →ₗ[ℚ] ℚ := (k * T) • LinearMap.id

theorem landauerLinear_apply (k T dS : ℚ) : landauerLinear k T dS = landauer_min k T dS := by
  simp [landauerLinear, landauer_min, smul_eq_mul]

/-- `landauer_additive` recovered as `map_add` of the bundled linear map. -/
theorem landauer_additive_of_linear (k T a b : ℚ) :
    landauer_min k T (a + b) = landauer_min k T a + landauer_min k T b := by
  simp only [← landauerLinear_apply, map_add]

/-- For `0 < k*T`, `landauer_min k T` is strictly monotone. -/
theorem landauer_strictMono (k T : ℚ) (Hk : 0 < k) (HT : 0 < T) :
    StrictMono (landauer_min k T) := fun _ _ h =>
  mul_lt_mul_of_pos_left h (HkT k T Hk HT)

/-- `landauer_min k T` as an order embedding `ℚ ↪o ℚ` (for `0 < k`, `0 < T`). -/
def landauerOrderEmbedding (k T : ℚ) (Hk : 0 < k) (HT : 0 < T) : ℚ ↪o ℚ :=
  OrderEmbedding.ofStrictMono (landauer_min k T) (landauer_strictMono k T Hk HT)

end TDLean.Spectral.LandauerBoundL
