/-
  TDLean.Spectral.ZeroFreeMVPDisk

  ORACLE: spectral-theory/ZeroFreeMVPDisk.v

  WHAT IS PROVED. One theorem, `zero_free_MVP_disk`: the mean value property of `log |F|` on a
  DISK. If `F` has derivative `Fp z` at every `z` with `|z| < R2`, `Fp` is differentiable
  there, `F z ≠ 0` there, and `0 < r < R2`, then every Riemann integrability witness `pr` of
  `t ↦ ln |F(r e^{it})|` on `[0, 2π]` integrates to `2π · ln |F(0)|`. This is the zero-free
  case of Jensen's formula on a disk. It is not a statement about `ζ`, `ξ`, or any zero count:
  the header's "cofactor bridge needed for n(r) = O(r)" is motivation only; no zero-counting
  bound is proved here or used.

  ROCQ ROUTE. A globally continuous cutoff of `F'/F`, its disk primitive `G`,
  `F = Cc · e^{G}` on an inner disk, the disk mean value of `G`, real parts.

  LEAN ROUTE. As in `ZeroFreeMVP`: `RiemannInt pr` is the interval integral
  (`RiemannInt.RiemannInt_eq`), `arc r = circleMap 0 r`, so the integral is
  `2π · Real.circleAverage (log ‖F ·‖) 0 r`; `F` is analytic on the open disk
  (`DifferentiableOn.analyticOnNhd`), and mathlib's
  `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` gives `log ‖F 0‖`.
  Rocq's `ln` is `Real.log` here (the arguments `‖F z‖` are `> 0`).

  MATHLIB IDENTIFICATION. `circleAverage_log_norm_disk`: for `F` differentiable and zero-free
  on `ball 0 R2` and `|r| < R2`, `Real.circleAverage (log ‖F ·‖) 0 r = log ‖F 0‖`.

  FINDINGS. True as stated. Redundant hypotheses: differentiability of `Fp`, and `0 < r` (any
  `|r| < R2` works). Not vacuous: `zero_free_MVP_disk_one_sub` applies it to `F z = 1 − z`,
  zero-free on `|z| < 1` but not entire (so outside `ZeroFreeMVP`), with a genuine witness.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannInt
import TDLean.Spectral.RiemannSumGeneral
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.ZeroFreeMVP
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.ZeroFreeMVPDisk

open Complex Set Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.RiemannInt

/-- mathlib form: for `F` differentiable and zero-free on `ball 0 R2` and `|r| < R2`, the
circle average of `log ‖F‖` over the circle of radius `r` about `0` is `log ‖F 0‖`. -/
theorem circleAverage_log_norm_disk {F : ℂ → ℂ} {R2 r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R2)) (hne : ∀ z ∈ ball (0 : ℂ) R2, F z ≠ 0)
    (hr : |r| < R2) :
    Real.circleAverage (fun z => Real.log ‖F z‖) 0 r = Real.log ‖F 0‖ := by
  have ha := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 R2 := closedBall_subset_ball hr
  exact AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (fun z hz => ha z (hsub hz))
    (fun z hz => hne z (hsub hz))

/-- The interval-integral form: `∫₀^{2π} log ‖F(r e^{it})‖ dt = 2π log ‖F 0‖`. -/
theorem integral_log_norm_disk {F : ℂ → ℂ} {R2 r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R2)) (hne : ∀ z ∈ ball (0 : ℂ) R2, F z ≠ 0)
    (hr : |r| < R2) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖F (arc r t)‖ = 2 * Real.pi * Real.log ‖F 0‖ := by
  have h := circleAverage_log_norm_disk hF hne hr
  rw [Real.circleAverage_def, smul_eq_mul] at h
  rw [arc_eq_circleMap, ← h, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- ORACLE: spectral-theory/ZeroFreeMVPDisk.v : zero_free_MVP_disk.
Zero-free mean value property on a disk: `∫₀^{2π} ln |F(r e^{it})| dt = 2π ln |F(0)|`
(Rocq `RiemannInt`, any witness), for `F` holomorphic and zero-free on `|z| < R2`,
`0 < r < R2`. Not a statement about `ζ` or a zero count. -/
theorem zero_free_MVP_disk (F Fp : ℂ → ℂ) (R2 r : ℝ) (Hr : 0 < r) (HrR2 : r < R2)
    (HFhol : ∀ z, ‖z‖ < R2 → HasDerivAt F (Fp z) z)
    (_HFphol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt Fp d z)
    (HFne0 : ∀ z, ‖z‖ < R2 → F z ≠ 0)
    (pr : Riemann_integrable (fun t => Real.log ‖F (arc r t)‖) 0 (2 * Real.pi)) :
    RiemannInt pr = 2 * Real.pi * Real.log ‖F 0‖ := by
  rw [RiemannInt_eq]
  refine integral_log_norm_disk (R2 := R2) ?_ ?_ (by rwa [abs_of_pos Hr])
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    exact (HFhol z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    exact HFne0 z hz

/-- Non-vacuity on a genuine disk: `F z = 1 − z` is zero-free on `|z| < 1` (not entire-and-
zero-free), and for `r = 1/2` a continuous-function witness exists. -/
noncomputable def witness_one_sub :
    Riemann_integrable (fun t => Real.log ‖1 - arc (1 / 2) t‖) 0 (2 * Real.pi) := by
  refine RiemannSumGeneral.riemann_integrable_of_continuousOn Real.two_pi_pos.le
    (Continuous.continuousOn ?_)
  rw [arc_eq_circleMap]
  refine (continuous_const.sub (continuous_circleMap 0 _)).norm.log fun t => ?_
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro h
  have := norm_circleMap_zero (1 / 2 : ℝ) t
  rw [← h] at this
  norm_num at this

/-- `zero_free_MVP_disk` applied to `F z = 1 − z`, `R2 = 1`, `r = 1/2`:
`∫₀^{2π} log |1 − e^{it}/2| dt = 0`. -/
theorem zero_free_MVP_disk_one_sub :
    RiemannInt witness_one_sub = 2 * Real.pi * Real.log ‖(1 : ℂ) - 0‖ := by
  refine zero_free_MVP_disk (fun z => 1 - z) (fun _ => -1) 1 (1 / 2) (by norm_num)
    (by norm_num) (fun z _ => ?_) (fun z _ => ⟨0, hasDerivAt_const _ _⟩) (fun z hz => ?_)
    witness_one_sub
  · simpa using (hasDerivAt_id z).const_sub 1
  · rw [sub_ne_zero]
    rintro rfl
    simp at hz

end TDLean.Spectral.ZeroFreeMVPDisk
