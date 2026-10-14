/-
  TDLean.Spectral.CCircleBound

  ORACLE: spectral-theory/CCircleBound.v

  What the Rocq file proves. The arc `arc r u = (r cos u, r sin u)` is `2π`-periodic
  (`arc_shift`, `arc_shift_sub`, for natural multiples `k`), and every `u` reduces to some
  `u' ∈ [0, 2π]` with `arc r u = arc r u'` (`arc_reduce`). Hence a `g : ℂ → ℂ` that is
  continuous along continuous curves (`CcontC g`) is bounded on the whole circle,
  `∃ M ≥ 0, ∀ u, ‖g (arc r u)‖ ≤ M` (`Ccont_circle_bounded`), via `Ccont_bounded` on `[0, 2π]`.

  mathlib identifications. `arc r = circleMap 0 r` (`CPathIntegral.arc_eq_circleMap`); the
  results are stated over `circleMap 0 r`. `arc_shift` is `Function.Periodic.nat_mul` of
  `periodic_circleMap`; `arc_reduce` is `toIcoMod` (`arc_reduce_toIcoMod`, which even gives
  `u' ∈ [0, 2π)`); `Ccont_circle_bounded` is the image of the compact sphere: for continuous
  `g` the bound is `sup_{‖z‖ = |r|} ‖g z‖` (`circle_bounded_of_continuous`, via
  `IsCompact.exists_bound_of_continuousOn` on `Metric.sphere 0 |r|`).

  Findings. All results true as stated; nothing vacuous. `cos_sub_period`, `sin_sub_period`
  are `Real.cos_periodic.sub_nat_mul_eq`, `Real.sin_periodic.sub_nat_mul_eq`. `CcontC g` is only used along the
  arc (Rocq: `Hg _ Ccont_arc`); the port takes `CcontC g` literally and also gives the
  `Continuous g` version. No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CContBounded
import TDLean.Spectral.CSegInt
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.MetricSpace.ProperSpace

namespace TDLean.Spectral.CCircleBound

open Real Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CSegInt TDLean.Spectral.CContBounded

/-- ORACLE: spectral-theory/CCircleBound.v : arc_shift. -/
theorem arc_shift (r x : ℝ) (k : ℕ) :
    circleMap 0 r (x + 2 * k * π) = circleMap 0 r x := by
  have := (periodic_circleMap (0 : ℂ) r).nat_mul k x
  rw [← this]; congr 1; ring

/-- The Rocq `arc` form of `arc_shift`. -/
theorem arc_shift' (r x : ℝ) (k : ℕ) : arc r (x + 2 * k * π) = arc r x := by
  rw [arc_eq_circleMap]; exact arc_shift r x k

/-- ORACLE: spectral-theory/CCircleBound.v : cos_sub_period. -/
theorem cos_sub_period (x : ℝ) (k : ℕ) : Real.cos (x - 2 * k * π) = Real.cos x := by
  have := Real.cos_periodic.sub_nat_mul_eq k (x := x)
  rw [← this]; congr 1; ring

/-- ORACLE: spectral-theory/CCircleBound.v : sin_sub_period. -/
theorem sin_sub_period (x : ℝ) (k : ℕ) : Real.sin (x - 2 * k * π) = Real.sin x := by
  have := Real.sin_periodic.sub_nat_mul_eq k (x := x)
  rw [← this]; congr 1; ring

/-- ORACLE: spectral-theory/CCircleBound.v : arc_shift_sub. -/
theorem arc_shift_sub (r x : ℝ) (k : ℕ) :
    circleMap 0 r (x - 2 * k * π) = circleMap 0 r x := by
  have := (periodic_circleMap (0 : ℂ) r).sub_nat_mul_eq k (x := x)
  rw [← this]; congr 1; ring

/-- Sharper `arc_reduce`: the representative is `toIcoMod`, in `[0, 2π)`. -/
theorem arc_reduce_toIcoMod (r u : ℝ) :
    toIcoMod two_pi_pos 0 u ∈ Ico 0 (2 * π) ∧
      circleMap 0 r u = circleMap 0 r (toIcoMod two_pi_pos 0 u) := by
  refine ⟨by simpa using toIcoMod_mem_Ico two_pi_pos 0 u, ?_⟩
  rw [toIcoMod, (periodic_circleMap (0 : ℂ) r).sub_zsmul_eq]

/-- ORACLE: spectral-theory/CCircleBound.v : arc_reduce. -/
theorem arc_reduce (r u : ℝ) :
    ∃ u', (0 ≤ u' ∧ u' ≤ 2 * π) ∧ circleMap 0 r u = circleMap 0 r u' := by
  obtain ⟨h1, h2⟩ := arc_reduce_toIcoMod r u
  exact ⟨_, ⟨h1.1, h1.2.le⟩, h2⟩

/-- ORACLE: spectral-theory/CCircleBound.v : Ccont_circle_bounded.
Hypothesis `CcontC g` (Rocq's notion, `CSegInt.CcontC`); the circle is `circleMap 0 r`. -/
theorem Ccont_circle_bounded (g : ℂ → ℂ) (r : ℝ) (hg : CcontC g) :
    ∃ M, 0 ≤ M ∧ ∀ u, ‖g (circleMap 0 r u)‖ ≤ M := by
  have hc : Continuous fun u => g (circleMap 0 r u) := by
    have := hg (arc r) ((Ccont_iff _).2 (by rw [arc_eq_circleMap]; exact Ccont_arc r))
    rw [arc_eq_circleMap] at this
    exact (Ccont_iff _).1 this
  obtain ⟨M, hM⟩ := Ccont_bounded hc 0 (2 * π) two_pi_pos.le
  refine ⟨|M|, abs_nonneg M, fun u => ?_⟩
  obtain ⟨u', hu', heq⟩ := arc_reduce r u
  rw [heq]
  exact (hM u' hu').trans (le_abs_self M)

/-- The `Continuous g` version, via compactness of the sphere: no periodicity needed. -/
theorem circle_bounded_of_continuous (g : ℂ → ℂ) (r : ℝ) (hg : Continuous g) :
    ∃ M, 0 ≤ M ∧ ∀ u, ‖g (circleMap 0 r u)‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_sphere (0 : ℂ) |r|).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => (hM _ ?_).trans (le_max_left _ _)⟩
  simp [norm_circleMap_zero]

end TDLean.Spectral.CCircleBound
