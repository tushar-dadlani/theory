/-
  TDLean.Spectral.PeriodShift

  ORACLE: spectral-theory/PeriodShift.v

  WHAT IS PROVED. The single Rocq result `int_period_shift`: for `f : ℝ → ℝ` with
  `f (x + 2π) = f x`, `∫ t in 0..2π, f (t + c) = ∫ t in 0..2π, f t`. `int_period_shift_coq`
  is the Rocq statement literally (every pair of Rocq Riemann-integrability witnesses).

  MATHLIB IDENTIFICATION. `Function.Periodic.intervalIntegral_add_eq` (the integral of a
  periodic function over a period does not depend on the starting point) composed with
  `intervalIntegral.integral_comp_add_right`. `RiemannInt` = `intervalIntegral` by
  `RiemannInt.RiemannInt_eq`.

  FINDINGS. True. The continuity hypothesis is not needed (`int_period_shift_of_periodic`):
  periodicity alone suffices for the Lebesgue integral, and the period `2π` can be any `T`.
  The Rocq proof (a primitive, FTC, a null derivative) is replaced by mathlib's
  fundamental-domain argument. Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannInt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace TDLean.Spectral.PeriodShift

open Real

/-- Shift invariance of a period integral, for any period `T` and no regularity. -/
theorem int_period_shift_of_periodic (f : ℝ → ℝ) (T c : ℝ) (hper : Function.Periodic f T) :
    ∫ t in (0 : ℝ)..T, f (t + c) = ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_comp_add_right f c, zero_add, add_comm T c]
  simpa using hper.intervalIntegral_add_eq c 0

/-- ORACLE: spectral-theory/PeriodShift.v : int_period_shift. The integral of a
`2π`-periodic function over one period is invariant under a shift of the variable
(the continuity hypothesis is unused: `int_period_shift_of_periodic`). -/
theorem int_period_shift (f : ℝ → ℝ) (c : ℝ) (_hcont : ∀ x, ContinuousAt f x)
    (hper : ∀ x, f (x + 2 * π) = f x) :
    ∫ t in (0 : ℝ)..2 * π, f (t + c) = ∫ t in (0 : ℝ)..2 * π, f t :=
  int_period_shift_of_periodic f (2 * π) c hper

/-- `int_period_shift` with Rocq's Riemann integrals, for any witnesses `pr1`, `pr2`. -/
theorem int_period_shift_coq (f : ℝ → ℝ) (c : ℝ) (hper : ∀ x, f (x + 2 * π) = f x)
    (pr1 : TDLean.Spectral.RiemannInt.Riemann_integrable (fun t => f (t + c)) 0 (2 * π))
    (pr2 : TDLean.Spectral.RiemannInt.Riemann_integrable f 0 (2 * π)) :
    TDLean.Spectral.RiemannInt.RiemannInt pr1 = TDLean.Spectral.RiemannInt.RiemannInt pr2 := by
  rw [TDLean.Spectral.RiemannInt.RiemannInt_eq, TDLean.Spectral.RiemannInt.RiemannInt_eq]
  exact int_period_shift_of_periodic f (2 * π) c hper

end TDLean.Spectral.PeriodShift
