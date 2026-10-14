/-
  TDLean.Spectral.ZeroFreeMVP

  ORACLE: spectral-theory/ZeroFreeMVP.v

  WHAT IS PROVED. One theorem, `zero_free_MVP`: the mean value property of `log |F|` for an
  ENTIRE, NOWHERE-ZERO function `F`. If `F` has derivative `Fp z` at every `z ∈ ℂ`, `Fp` is
  entire, `F z ≠ 0` for every `z`, `Fp/F` is `CcontC` and `0 < R`, then for every Riemann
  integrability witness `pr` of `t ↦ ln |F(R e^{it})|` on `[0, 2π]`,
  `RiemannInt pr = 2π · ln |F(0)|`. This is the zero-free case of Jensen's formula (no zeros
  in the disc, so no zero term). It is NOT a zero-free region for ζ, nor a statement about ζ
  at all: ζ is not entire (pole at `s = 1`) and has zeros (`−2, −4, …`), so it never satisfies
  the hypotheses. The repository's ζ non-vanishing on `Re s = 1` (`TDLean.Zeta.NonVanishing`)
  is unrelated. The "zero-free" in the name is the hypothesis on `F`.

  ROCQ ROUTE. `F = Cc · e^{G}` (`CLogFExpEntire.logF_exp_entire`), the mean value of the
  entire `G` (`CCauchyFormula.M_const`, `meanval0`), real parts, `ln |F| = ln |Cc| + Re G`.

  LEAN ROUTE. `RiemannInt pr` is the interval integral (`RiemannInt.RiemannInt_eq`, exact),
  `arc R = circleMap 0 R` (`CPathIntegral.arc_eq_circleMap`), so the integral is
  `2π · Real.circleAverage (log ‖F ·‖) 0 R`, and mathlib's
  `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` (harmonicity of `log ‖F‖`,
  `AnalyticAt.harmonicAt_log_norm`, plus `HarmonicOnNhd.circleAverage_eq`) gives `log ‖F 0‖`.
  Rocq's `ln` is `Real.log` here: the arguments `‖F z‖` are `> 0` (DICTIONARY, `ln`, cond.
  satisfied).

  MATHLIB IDENTIFICATION. `circleAverage_log_norm_entire`: for `F` entire and zero-free,
  `Real.circleAverage (fun z => Real.log ‖F z‖) 0 R = Real.log ‖F 0‖`, for every real `R`.
  Also the Rocq route's identity `log ‖F‖ = Re G` is `CLogFExpEntire.log_norm_eq_re`.

  FINDINGS. True as stated, not vacuous (`zero_free_MVP_exp`: `F = exp`, with a genuine
  `Riemann_integrable` witness). Redundant hypotheses: holomorphy of `Fp` and `CcontC (Fp/F)`
  (as in `CLogFExpEntire`), and `0 < R` (any real `R` works, `R = 0` trivially); only
  `Differentiable ℂ F` and `F ≠ 0` everywhere are needed (`zero_free_MVP_mathlib`). Zero-free
  on the closed disc `‖z‖ ≤ |R|` would suffice (mathlib's lemma is local); the Rocq header's
  "other half" (`JensenZeroFactor`, the zero factor) is not in this file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannInt
import TDLean.Spectral.RiemannSumGeneral
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CLogFExpEntire
import TDLean.Spectral.CHoloCcontC
import TDLean.Spectral.CCauchyFormula
import Mathlib.Analysis.Complex.JensenFormula

namespace TDLean.Spectral.ZeroFreeMVP

open Complex Set Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
  TDLean.Spectral.RiemannInt

/-- mathlib form: for `F` entire and nowhere zero, the circle average of `log ‖F‖` over the
circle of any radius `R` about `0` is `log ‖F 0‖`. -/
theorem circleAverage_log_norm_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : ∀ z, F z ≠ 0) (R : ℝ) :
    Real.circleAverage (fun z => Real.log ‖F z‖) 0 R = Real.log ‖F 0‖ :=
  AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
    (fun z _ => hF.analyticAt z) (fun z _ => hne z)

/-- The interval-integral form, with only `Differentiable ℂ F` and `F ≠ 0` (no `0 < R`):
`∫₀^{2π} log ‖F(R e^{it})‖ dt = 2π log ‖F 0‖`. -/
theorem integral_log_norm_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : ∀ z, F z ≠ 0) (R : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖F (arc R t)‖ = 2 * Real.pi * Real.log ‖F 0‖ := by
  have h := circleAverage_log_norm_entire hF hne R
  rw [Real.circleAverage_def, smul_eq_mul] at h
  rw [arc_eq_circleMap, ← h, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The Rocq statement with the redundant hypotheses dropped: any witness `pr` of Riemann
integrability of `t ↦ log ‖F(R e^{it})‖` on `[0, 2π]` integrates to `2π log ‖F 0‖`, for
`F` entire and zero-free and any real `R`. -/
theorem zero_free_MVP_mathlib {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∀ z, F z ≠ 0)
    (R : ℝ) (pr : Riemann_integrable (fun t => Real.log ‖F (arc R t)‖) 0 (2 * Real.pi)) :
    RiemannInt pr = 2 * Real.pi * Real.log ‖F 0‖ := by
  rw [RiemannInt_eq, integral_log_norm_entire hF hne R]

/-- ORACLE: spectral-theory/ZeroFreeMVP.v : zero_free_MVP.
Mean value property of `ln |F|` for an entire nowhere-zero `F`:
`∫₀^{2π} ln |F(R e^{it})| dt = 2π ln |F(0)|` (Rocq `RiemannInt`, any witness). Not a statement
about ζ or a zero-free region. -/
theorem zero_free_MVP (F Fp : ℂ → ℂ) (Rr : ℝ)
    (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (_HFphol : ∀ z, ∃ d, HasDerivAt Fp d z)
    (HFne0 : ∀ z, F z ≠ 0)
    (_HcontG : CcontC fun w => Fp w * (F w)⁻¹)
    (_HRr : 0 < Rr)
    (pr : Riemann_integrable (fun t => Real.log ‖F (arc Rr t)‖) 0 (2 * Real.pi)) :
    RiemannInt pr = 2 * Real.pi * Real.log ‖F 0‖ :=
  zero_free_MVP_mathlib (fun z => (HFhol z).differentiableAt) HFne0 Rr pr

/-- A Riemann integrability witness exists whenever `F` is continuous, so the conclusion of
`zero_free_MVP` is never about an empty set of witnesses. -/
noncomputable def riemann_integrable_log_norm {F : ℂ → ℂ} (hF : Continuous F)
    (hne : ∀ z, F z ≠ 0) (R : ℝ) :
    Riemann_integrable (fun t => Real.log ‖F (arc R t)‖) 0 (2 * Real.pi) :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn Real.two_pi_pos.le
    (Continuous.continuousOn (by
      rw [arc_eq_circleMap]
      exact ((hF.comp (continuous_circleMap 0 R)).norm).log fun t => norm_ne_zero_iff.2 (hne _)))

/-- Non-vacuity: `F = exp` satisfies every hypothesis of `zero_free_MVP`, with a genuine
witness; the conclusion is `∫₀^{2π} R cos t dt = 0`. -/
theorem zero_free_MVP_exp (R : ℝ) (hR : 0 < R) :
    RiemannInt (riemann_integrable_log_norm continuous_exp exp_ne_zero R)
      = 2 * Real.pi * Real.log ‖exp 0‖ :=
  zero_free_MVP exp exp R (fun z => hasDerivAt_exp z) (fun z => ⟨_, hasDerivAt_exp z⟩)
    exp_ne_zero (CcontC_of_continuous (continuous_exp.mul (continuous_exp.inv₀ exp_ne_zero)))
    hR _

end TDLean.Spectral.ZeroFreeMVP
