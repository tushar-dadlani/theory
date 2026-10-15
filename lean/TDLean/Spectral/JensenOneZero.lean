/-
  TDLean.Spectral.JensenOneZero

  ORACLE: spectral-theory/JensenOneZero.v

  WHAT IS PROVED. One theorem, `jensen_one_zero`: Jensen's formula for `F(z) = (z − a)·G(z)`
  with `G` entire and nowhere zero and `0 < a < R` real: for every Riemann-integrability witness
  `prF` of `t ↦ ln |F(R e^{it})|` on `[0, 2π]`,
  `RiemannInt prF = 2π (ln |F(0)| + ln (R/a))`.
  Rocq route (kept in spirit): `ln |F| = ln |R e^{it} − a| + ln |G|` pointwise, the zero factor
  integrates to `2π ln R` (`JensenZeroFactor`), the zero-free part to `2π ln |G(0)|`
  (`ZeroFreeMVP`), and `ln |F(0)| = ln a + ln |G(0)|`.

  TRANSCRIPTION. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `arc` is `CPathIntegral.arc`
  (`= circleMap 0 R`), `RiemannInt pr` is the interval integral (`RiemannInt.RiemannInt_eq`,
  every witness). Rocq's `ln` is `Real.log`: every argument is `> 0` (the integrand never
  vanishes since `a < R`, and `G ≠ 0`; `a > 0`, `R/a > 0`).

  MATHLIB IDENTIFICATIONS / HONEST FORM (beyond Rocq).
  * `integral_log_norm_one_zero`: the interval-integral form for every COMPLEX `a` with
    `0 < ‖a‖ < R` and every entire zero-free `G` — only `Differentiable ℂ G` and `G ≠ 0` used.
  * `circleAverage_log_norm_one_zero`: the same as a circle average
    (`Real.circleAverage (log ‖F‖) 0 R = log ‖F 0‖ + log (R/‖a‖)`), i.e. the one-zero case of
    mathlib's Jensen formula (`JensenZeroFactor.jensen_formula`).
  * `jensen_one_zero_exp`: non-vacuity, `G = exp`, `a = 1`, `R = 2`, with a genuine witness.

  FINDINGS. True as stated, not vacuous. Redundant hypotheses: the witness `prG` (it never
  enters the conclusion, and one exists since the integrand is continuous), holomorphy of
  `Gp` and `CcontC (Gp/G)`; `a` may be any complex number with `0 < ‖a‖ < R`. The header's
  "Hadamard keystone" / zero-count `n(r) = O(r)` is not in this file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenZeroFactor
import TDLean.Spectral.ZeroFreeMVP

namespace TDLean.Spectral.JensenOneZero

open Complex Real TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt

/-- `arc R t = R e^{it}`. -/
theorem arc_eq_exp (R t : ℝ) : arc R t = (R : ℂ) * Complex.exp (t * Complex.I) := by
  rw [arc_eq_circleMap, circleMap, zero_add]

/-- **One-zero Jensen, honest form.** For `G` entire and nowhere zero and complex `a` with
`0 < ‖a‖ < R`: `∫_0^{2π} log ‖(R e^{it} − a) G(R e^{it})‖ dt = 2π (log ‖F 0‖ + log (R/‖a‖))`,
`F z = (z − a) G z`. -/
theorem integral_log_norm_one_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∀ z, G z ≠ 0)
    {a : ℂ} {R : ℝ} (ha0 : 0 < ‖a‖) (haR : ‖a‖ < R) :
    ∫ t in (0 : ℝ)..2 * π, Real.log ‖(arc R t - a) * G (arc R t)‖
      = 2 * π * (Real.log ‖(0 - a) * G 0‖ + Real.log (R / ‖a‖)) := by
  have hR : 0 < R := ha0.trans haR
  have hX : ∀ t, arc R t - a ≠ 0 := by
    intro t h
    have : ‖arc R t‖ = R := by
      rw [arc_eq_circleMap, norm_circleMap_zero, abs_of_pos hR]
    rw [sub_eq_zero] at h
    rw [h] at this
    linarith
  have hcX : Continuous fun t => Real.log ‖arc R t - a‖ := by
    rw [arc_eq_circleMap]
    exact ((continuous_circleMap 0 R).sub continuous_const).norm.log fun t => by
      rw [← arc_eq_circleMap] at *; exact norm_ne_zero_iff.2 (hX t)
  have hcG : Continuous fun t => Real.log ‖G (arc R t)‖ := by
    rw [arc_eq_circleMap]
    exact (hG.continuous.comp (continuous_circleMap 0 R)).norm.log fun t =>
      norm_ne_zero_iff.2 (hne _)
  have hpt : ∀ t, Real.log ‖(arc R t - a) * G (arc R t)‖
      = Real.log ‖arc R t - a‖ + Real.log ‖G (arc R t)‖ := fun t => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hX t)) (norm_ne_zero_iff.2 (hne _))]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hcX.intervalIntegrable _ _) (hcG.intervalIntegrable _ _),
    ZeroFreeMVP.integral_log_norm_entire hG hne R]
  have hZ : ∫ t in (0 : ℝ)..2 * π, Real.log ‖arc R t - a‖ = 2 * π * Real.log R := by
    simp_rw [arc_eq_exp]
    exact JensenZeroFactor.jensen_zero_factor_complex a R hR haR.le
  rw [hZ, zero_sub, norm_mul, norm_neg,
    Real.log_mul ha0.ne' (norm_ne_zero_iff.2 (hne 0)), Real.log_div hR.ne' ha0.ne']
  ring

/-- The circle-average form: `circleAverage (log ‖F‖) 0 R = log ‖F 0‖ + log (R/‖a‖)` for
`F z = (z − a) G z`, `G` entire zero-free, `0 < ‖a‖ < R`. -/
theorem circleAverage_log_norm_one_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) {a : ℂ} {R : ℝ} (ha0 : 0 < ‖a‖) (haR : ‖a‖ < R) :
    Real.circleAverage (fun z => Real.log ‖(z - a) * G z‖) 0 R
      = Real.log ‖(0 - a) * G 0‖ + Real.log (R / ‖a‖) := by
  have h := integral_log_norm_one_zero hG hne ha0 haR
  rw [arc_eq_circleMap] at h
  rw [Real.circleAverage_def, smul_eq_mul, h, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- ORACLE: spectral-theory/JensenOneZero.v : jensen_one_zero.
Jensen's formula with one real zero `0 < a < R`: for `F z = (z − a) G z`, `G` entire and nowhere
zero, every witness `prF` gives `RiemannInt prF = 2π (ln |F(0)| + ln (R/a))`. -/
theorem jensen_one_zero (G Gp : ℂ → ℂ) (a Rr : ℝ)
    (HGhol : ∀ z, HasDerivAt G (Gp z) z)
    (_HGphol : ∀ z, ∃ d, HasDerivAt Gp d z)
    (HGne0 : ∀ z, G z ≠ 0)
    (_HcontG : CcontC fun w => Gp w * (G w)⁻¹)
    (Ha : 0 < a ∧ a < Rr)
    (_prG : Riemann_integrable (fun t => Real.log ‖G (arc Rr t)‖) 0 (2 * π))
    (prF : Riemann_integrable
      (fun t => Real.log ‖(arc Rr t - (a : ℂ)) * G (arc Rr t)‖) 0 (2 * π)) :
    RiemannInt prF = 2 * π * (Real.log ‖(0 - (a : ℂ)) * G 0‖ + Real.log (Rr / a)) := by
  have ha : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg Ha.1.le]
  rw [RiemannInt_eq, integral_log_norm_one_zero (fun z => (HGhol z).differentiableAt) HGne0
    (by rw [ha]; exact Ha.1) (by rw [ha]; exact Ha.2), ha]

/-- A genuine witness: the integrand is continuous (no zero on the circle). -/
noncomputable def riemann_integrable_one_zero {G : ℂ → ℂ} (hG : Continuous G)
    (hne : ∀ z, G z ≠ 0) (a R : ℝ) (Ha : 0 < a ∧ a < R) :
    Riemann_integrable (fun t => Real.log ‖(arc R t - (a : ℂ)) * G (arc R t)‖) 0 (2 * π) :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn Real.two_pi_pos.le
    (Continuous.continuousOn (by
      have hX : ∀ t, arc R t - (a : ℂ) ≠ 0 := by
        intro t h
        have h1 : ‖arc R t‖ = R := by
          rw [arc_eq_circleMap, norm_circleMap_zero, abs_of_pos (Ha.1.trans Ha.2)]
        rw [sub_eq_zero] at h
        rw [h, Complex.norm_real, Real.norm_of_nonneg Ha.1.le] at h1
        linarith [Ha.2]
      have hc : Continuous (arc R) := by rw [arc_eq_circleMap]; exact continuous_circleMap 0 R
      exact ((hc.sub continuous_const).mul (hG.comp hc)).norm.log fun t =>
        norm_ne_zero_iff.2 (mul_ne_zero (hX t) (hne _))))

/-- Non-vacuity: `G = exp`, `a = 1`, `R = 2` satisfy every hypothesis, with genuine witnesses;
the conclusion is `∫ = 2π ln 2`. -/
theorem jensen_one_zero_exp :
    RiemannInt (riemann_integrable_one_zero continuous_exp exp_ne_zero 1 2 (by norm_num))
      = 2 * π * Real.log 2 := by
  rw [jensen_one_zero Complex.exp Complex.exp 1 2 (fun z => hasDerivAt_exp z)
    (fun z => ⟨_, hasDerivAt_exp z⟩) exp_ne_zero
    (CcontC_of_continuous (continuous_exp.mul (continuous_exp.inv₀ exp_ne_zero)))
    (by norm_num) (ZeroFreeMVP.riemann_integrable_log_norm continuous_exp exp_ne_zero 2)]
  simp

end TDLean.Spectral.JensenOneZero
