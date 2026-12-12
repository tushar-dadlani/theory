/-
  TDLean.Geometry.Flow -- the flow `Flow.v` names and never constructs.

  ORACLE: geometry-metric/Flow.v (Flow, disc_is_fixed_point, discrete_flow_integrates_vf,
          eigenflow_is_exponential_map)

  `Flow.v` declares a record `Flow` that is never inhabited, proves that `1/(n+1)` decreases, and
  posits two axioms whose conclusion is `True` (`discrete_flow_integrates_vf`,
  `eigenflow_is_exponential_map`: vacuous). Its "integration" step `x + (1 − x)` lands on `1` in one
  step from every `x`, so it integrates nothing.

  **Absent in Rocq, here:** the flow of the vector field `x' = 1 − x` on ℝ,
  `φ_t(x) = 1 − (1 − x)e^{−t}`: it solves the ODE (`hasDerivAt_flow`), is a one-parameter group
  (`flow_add`, `flow_zero`), has `1` as unique fixed point (`flow_fixed_iff`), and every orbit
  converges to `1` (`flow_tendsto`): the "unique attracting fixed point" the banner claims.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace TDLean.Geometry.Flow

open Real Filter Topology

/-- The flow of `x' = 1 − x`. -/
noncomputable def flow (t x : ℝ) : ℝ := 1 - (1 - x) * exp (-t)

theorem flow_zero (x : ℝ) : flow 0 x = x := by simp [flow]

/-- One-parameter group: `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem flow_add (s t x : ℝ) : flow (s + t) x = flow s (flow t x) := by
  simp only [flow, neg_add, exp_add]; ring

/-- ORACLE: Flow.v : discrete_flow_integrates_vf -- an `Axiom` with conclusion `True` there; here
  `φ` integrates the vector field `1 − x`. -/
theorem hasDerivAt_flow (t x : ℝ) : HasDerivAt (fun t => flow t x) (1 - flow t x) t := by
  have h := ((hasDerivAt_neg t).exp).const_mul (1 - x)
  have h2 := h.const_sub 1
  convert h2 using 1
  simp [flow]

/-- ORACLE: Flow.v : disc_is_fixed_point -- there `1 = 1`; here `1` is the unique fixed point of
  every `φ_t`, `t ≠ 0`. -/
theorem flow_fixed_iff {t : ℝ} (ht : t ≠ 0) (x : ℝ) : flow t x = x ↔ x = 1 := by
  constructor
  · intro h
    have he : exp (-t) ≠ 1 := by
      rw [Ne, exp_eq_one_iff]; exact neg_ne_zero.2 ht
    have : (1 - x) * (exp (-t) - 1) = 0 := by unfold flow at h; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd (sub_eq_zero.1 h1) he
  · rintro rfl; simp [flow]

/-- Every orbit converges to the attractor `1`. -/
theorem flow_tendsto (x : ℝ) : Tendsto (fun t => flow t x) atTop (𝓝 1) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero).const_mul (1 - x)
  have h2 := h.const_sub 1
  simpa [flow] using h2

end TDLean.Geometry.Flow
