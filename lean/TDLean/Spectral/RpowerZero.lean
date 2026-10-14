/-
  TDLean.Spectral.RpowerZero

  ORACLE: spectral-theory/RpowerZero.v

  What is proved. With Coq's `Rpower x y = exp (y · ln x)` transcribed as `Rpower`:
    * `Rpower_pos'`: `0 < Rpower x y` for all `x, y`;
    * `Rpower_base_lt`: for `a > 0`, `Rpower` is strictly increasing in the base on `(0, ∞)`;
    * `Rpower_pos_cv0`: if `a > 0`, `e k > 0` for all `k`, and `e → 0`, then `e^a → 0`.

  Mathlib identifications. `Rpower_eq_rpow`: for `x > 0`, `Rpower x y = x ^ y` (`Real.rpow`).
  Coq `Un_cv e l` is the ε–N definition, i.e. `Tendsto e atTop (𝓝 l)`
  (`Metric.tendsto_atTop`), which is how it is stated here. The limit is then continuity of
  `x ↦ x ^ a` at `0` (`Real.continuousAt_rpow_const`) and `0 ^ a = 0`.

  Conventions / findings. Off `(0, ∞)` the two transcriptions differ: Coq's `ln` is `0` on
  `x ≤ 0`, mathlib's `Real.log x = log |x|`. No statement here depends on it (every use has a
  positive base, and `Rpower_pos'` holds for any `log`). The hypothesis `∀ k, 0 < e k` is
  needed by Coq's proof, but the conclusion holds for nonnegative `e` too
  (`rpow_tendsto_zero_of_nonneg`). All results true; nothing vacuous.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace TDLean.Spectral.RpowerZero

open Filter Topology

/-- Coq's `Rpower x y = exp (y * ln x)`. -/
noncomputable def Rpower (x y : ℝ) : ℝ := Real.exp (y * Real.log x)

theorem Rpower_eq_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : Rpower x y = x ^ y := by
  rw [Real.rpow_def_of_pos hx, Rpower, mul_comm]

/-- ORACLE: spectral-theory/RpowerZero.v : Rpower_pos'. -/
theorem Rpower_pos' (x y : ℝ) : 0 < Rpower x y := Real.exp_pos _

/-- ORACLE: spectral-theory/RpowerZero.v : Rpower_base_lt. -/
theorem Rpower_base_lt (a x y : ℝ) (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    Rpower x a < Rpower y a := by
  rw [Rpower_eq_rpow hx, Rpower_eq_rpow (hx.trans hxy)]
  exact Real.rpow_lt_rpow hx.le hxy ha

/-- The limit for nonnegative sequences, in mathlib's `rpow`. -/
theorem rpow_tendsto_zero_of_nonneg {a : ℝ} (ha : 0 < a) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun k => e k ^ a) atTop (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at hc
  exact hc.comp he

/-- ORACLE: spectral-theory/RpowerZero.v : Rpower_pos_cv0.
  `ε_k^a → 0` when `ε_k > 0`, `ε_k → 0` and `a > 0` (`Un_cv` as `Tendsto`). -/
theorem Rpower_pos_cv0 (a : ℝ) (ha : 0 < a) (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hcv : Tendsto e atTop (𝓝 0)) : Tendsto (fun k => Rpower (e k) a) atTop (𝓝 0) := by
  have : (fun k => Rpower (e k) a) = fun k => e k ^ a := funext fun k => Rpower_eq_rpow (he k) a
  rw [this]
  exact rpow_tendsto_zero_of_nonneg ha hcv

/-- Non-vacuity: `(1/(k+1))^(1/2) → 0`. -/
theorem Rpower_pos_cv0_nonvacuous :
    Tendsto (fun k : ℕ => Rpower (1 / ((k : ℝ) + 1)) (1 / 2)) atTop (𝓝 0) :=
  Rpower_pos_cv0 _ (by norm_num) _ (fun k => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

end TDLean.Spectral.RpowerZero
