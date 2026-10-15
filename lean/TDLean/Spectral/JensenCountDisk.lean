/-
  TDLean.Spectral.JensenCountDisk

  ORACLE: spectral-theory/JensenCountDisk.v

  WHAT THE ROCQ FILE PROVES. Jensen's counting inequality with a disc cofactor
  (`jensen_count_D`): for `F = (∏_{ρ ∈ l} (z − ρ)) · G`, `G` holomorphic and zero-free on
  `|z| < R₂` only, `0 < R < R₂`, all `0 < |ρ| < R`:
    `#{ρ ∈ l : |ρ| ≤ R/2} · ln 2 ≤ (1/2π) ∫₀^{2π} ln |F(R e^{it})| dt − ln |F(0)|`.
  It is `JensenCount.jensen_count` with the cofactor hypotheses relaxed from entire to disc,
  via `JensenMultiZeroDisk.jensen_multi_zero_D` and `JensenCount.count_bound`. The single Rocq
  result is ported.

  TRANSCRIPTION. As in `JensenCount`: `Cmod` is `‖·‖`, `is_Cderiv` is `HasDerivAt`, `INR` the
  cast, `RiemannInt pr` the interval integral (every witness), `ln` is `Real.log`.

  MATHLIB IDENTIFICATION (beyond Rocq). `jensen_count_circleAverage_disk`: with only
  `DifferentiableOn ℂ G (ball 0 R₂)`, `G ≠ 0` there, and any radius `r > 0`,
  `#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`.

  FINDINGS. True as stated, not vacuous (the hypotheses are those of
  `JensenMultiZeroDisk.jensen_multi_zero_D`, which has a genuine instance). The derivative
  `Gp` and the holomorphy of `Gp` are redundant. Despite the header's mention of the `ξ`
  cofactor `ξ/P_R`, nothing about `ξ` or `ζ` is proved: `G` is abstract and `l` is a finite
  list. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenCount
import TDLean.Spectral.JensenMultiZeroDisk

namespace TDLean.Spectral.JensenCountDisk

open Complex Real Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt TDLean.Spectral.JensenMultiZero TDLean.Spectral.JensenCount

/-- ORACLE: spectral-theory/JensenCountDisk.v : jensen_count_D.
**Jensen's counting inequality, disc cofactor**: `G` holomorphic and zero-free on `|z| < R₂`,
`0 < R < R₂`, all `0 < |ρ| < R`; for every witness `pr`,
`#{|ρ| ≤ R/2} · ln 2 ≤ RiemannInt pr / (2π) − ln |F(0)|`, `F = prodfac l · G`. -/
theorem jensen_count_D (G Gp : ℂ → ℂ) (R2 Rr : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (HRR2 : Rr < R2) (HGhol : ∀ z, ‖z‖ < R2 → HasDerivAt G (Gp z) z)
    (HGphol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt Gp d z)
    (HGne0 : ∀ z, ‖z‖ < R2 → G z ≠ 0)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr)
    (pr : Riemann_integrable
      (fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖) 0 (2 * π)) :
    (count_le (Rr / 2) l : ℝ) * Real.log 2
      ≤ RiemannInt pr / (2 * π) - Real.log ‖prodfac l 0 * G 0‖ := by
  have HC0 : ‖(0 : ℂ)‖ < R2 := by rw [norm_zero]; linarith
  rw [JensenMultiZeroDisk.jensen_multi_zero_D G Gp R2 Rr HR HRR2 HGhol HGphol HGne0 l
    (fun r hr => (Hin r hr).2) pr]
  have hne := prodfac_C0_ne0 l fun r hr => (Hin r hr).1
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hne) (norm_ne_zero_iff.2 (HGne0 0 HC0))]
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpi]
  have := count_bound Rr l HR Hin
  linarith

/-- **Jensen's counting inequality, disc cofactor, mathlib form**: `G` differentiable and
zero-free on `ball 0 R₂`, `0 < R < R₂`, `0 < |ρ| < R`, any `r > 0`:
`#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`. -/
theorem jensen_count_circleAverage_disk {G : ℂ → ℂ} {R2 Rr r : ℝ}
    (hG : DifferentiableOn ℂ G (ball 0 R2)) (hne : ∀ z ∈ ball (0 : ℂ) R2, G z ≠ 0)
    (HR : 0 < Rr) (HRR2 : Rr < R2) (hr : 0 < r) (l : List ℂ)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le r l : ℝ) * Real.log (Rr / r)
      ≤ Real.circleAverage (fun z => Real.log ‖prodfac l z * G z‖) 0 Rr
        - Real.log ‖prodfac l 0 * G 0‖ := by
  rw [JensenMultiZeroDisk.circleAverage_log_norm_multi_zero_disk hG hne HR HRR2 l
    fun r hr => (Hin r hr).2]
  have hp := prodfac_C0_ne0 l fun r hr => (Hin r hr).1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R2 := mem_ball_self (HR.trans HRR2)
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 (hne 0 h0))]
  have := count_bound_gen Rr r l hr Hin
  linarith

end TDLean.Spectral.JensenCountDisk
