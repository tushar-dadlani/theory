/-
  TDLean.Spectral.JensenCountZeros

  ORACLE: spectral-theory/JensenCountZeros.v

  WHAT THE ROCQ FILE PROVES. One result, `jensen_count_zeros`: if `F = prodfac l · G`
  everywhere, `G` pointwise continuous, holomorphic on `|z| < 2R₂ + 1` and zero-free on
  `|z| < R₂`, `0 < R < R₂`, all `0 < |ρ| < R` for `ρ ∈ l`, then for every Riemann witness
  `pr` of `t ↦ ln |F(R e^{it})|` on `[0, 2π]`:
    `#{ρ ∈ l : |ρ| ≤ R/2} · ln 2 ≤ RiemannInt pr / (2π) − ln |F(0)|`.
  It is `JensenCountDisk.jensen_count_D` with the named derivative pair manufactured by
  `CDerivHoloDisk.holo_deriv_fun_radius`. Ported.

  TRANSCRIPTION (`DICTIONARY.md`). `Cmod` is `‖·‖`, `is_Cderiv` is `HasDerivAt`, `INR` the
  cast, `In` is `∈`, `ptcont` is `CZeroListFactor.ptcont` (`↔ Continuous`), `RiemannInt pr`
  the ported Riemann integral, `ln` is `Real.log`.

  MATHLIB IDENTIFICATION (beyond Rocq). `jensen_count_zeros_circleAverage`: with only
  `DifferentiableOn ℂ G (ball 0 R₂)`, `G ≠ 0` there, and any `r > 0`,
  `#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`
  (mathlib's `Real.circleAverage`, via `JensenCountDisk.jensen_count_circleAverage_disk`).

  FINDINGS. True as stated, not vacuous (the hypotheses are those of `jensen_count_D`). The
  continuity of `G` and its holomorphy on the larger disc `|z| < 2R₂ + 1` are artifacts of the
  Cauchy-tower derivative; holomorphy on `|z| < R₂` suffices (honest form above). As the Rocq
  header says, the zero-freeness of the cofactor is assumed, so `l` need not be all zeros of
  `F`; the bound counts only the listed points. Nothing about `ξ` or `ζ` is proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenCountDisk
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CZeroListFactor

namespace TDLean.Spectral.JensenCountZeros

open Complex Real Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt TDLean.Spectral.JensenMultiZero TDLean.Spectral.JensenCount

/-- ORACLE: spectral-theory/JensenCountZeros.v : jensen_count_zeros.
**Jensen count about `F` itself**: `F = prodfac l · G`, `G` continuous, holomorphic on
`|z| < 2R₂ + 1`, zero-free on `|z| < R₂`; `0 < R < R₂`, `0 < |ρ| < R`. For every witness
`pr`: `#{|ρ| ≤ R/2} · ln 2 ≤ RiemannInt pr / (2π) − ln |F(0)|`. -/
theorem jensen_count_zeros (F G : ℂ → ℂ) (R2 Rr : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (HRR2 : Rr < R2) (Hid : ∀ z, F z = prodfac l z * G z)
    (HGptc : CZeroListFactor.ptcont G)
    (HGhol : ∀ z, ‖z‖ < 2 * R2 + 1 → ∃ d, HasDerivAt G d z)
    (HGne0 : ∀ z, ‖z‖ < R2 → G z ≠ 0)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr)
    (pr : Riemann_integrable (fun t => Real.log ‖F (arc Rr t)‖) 0 (2 * π)) :
    (count_le (Rr / 2) l : ℝ) * Real.log 2
      ≤ RiemannInt pr / (2 * π) - Real.log ‖F 0‖ := by
  obtain ⟨Gp, HGp, HGpp⟩ :=
    CDerivHoloDisk.holo_deriv_fun_radius G R2 (HR.trans HRR2) HGptc HGhol
  have hF : F = fun z => prodfac l z * G z := funext Hid
  subst hF
  exact JensenCountDisk.jensen_count_D G Gp R2 Rr l HR HRR2 HGp HGpp HGne0 Hin pr

/-- **Honest form, mathlib's circle average.** `F = prodfac l · G` with `G` holomorphic and
zero-free on `ball 0 R₂` only, `0 < R < R₂`, `0 < |ρ| < R`, any `r > 0`:
`#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`. -/
theorem jensen_count_zeros_circleAverage {F G : ℂ → ℂ} {R2 Rr r : ℝ} (l : List ℂ)
    (Hid : ∀ z, F z = prodfac l z * G z) (hG : DifferentiableOn ℂ G (ball 0 R2))
    (hne : ∀ z ∈ ball (0 : ℂ) R2, G z ≠ 0) (HR : 0 < Rr) (HRR2 : Rr < R2) (hr : 0 < r)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le r l : ℝ) * Real.log (Rr / r)
      ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 Rr - Real.log ‖F 0‖ := by
  have hF : F = fun z => prodfac l z * G z := funext Hid
  subst hF
  exact JensenCountDisk.jensen_count_circleAverage_disk hG hne HR HRR2 hr l Hin

/-- The Rocq radius `r = R/2`, circle-average form: `#{|ρ| ≤ R/2} · log 2 ≤
circleAverage (log ‖F‖) 0 R − log ‖F 0‖`. -/
theorem jensen_count_zeros_half {F G : ℂ → ℂ} {R2 Rr : ℝ} (l : List ℂ)
    (Hid : ∀ z, F z = prodfac l z * G z) (hG : DifferentiableOn ℂ G (ball 0 R2))
    (hne : ∀ z ∈ ball (0 : ℂ) R2, G z ≠ 0) (HR : 0 < Rr) (HRR2 : Rr < R2)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le (Rr / 2) l : ℝ) * Real.log 2
      ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 Rr - Real.log ‖F 0‖ := by
  have h := jensen_count_zeros_circleAverage l Hid hG hne HR HRR2 (half_pos HR) Hin
  rwa [div_div_cancel₀ HR.ne'] at h

end TDLean.Spectral.JensenCountZeros
