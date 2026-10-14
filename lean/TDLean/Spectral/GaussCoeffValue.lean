/-
  TDLean.Spectral.GaussCoeffValue

  ORACLE: spectral-theory/GaussCoeffValue.v

  WHAT IS PROVED. One Rocq theorem, `coeff_value`: for `t > 0` and `m ∈ ℕ`,
  `∫_0^1 gTheta_partial t x M · cos(2πxm) dx → (1/√t)·e^{−πm²/t}` as `M → ∞` (for every
  family of Rocq integrability witnesses). Proof as in Rocq: `GaussPeriodInt.period_integral`
  rewrites the `M`-th integral as `∫_{−(M+1)}^{M+1}` of the scaled Gaussian, whose limit is
  `GaussScaledTransform.scaled_transform` along the shifted subsequence `N = M + 1`.

  BEYOND ROCQ. The Rocq header says it "sidesteps" integrating the periodisation itself
  (`gauss_theta` carries proof arguments in Rocq). Here it is done:
  `gauss_theta_cos_coeff` proves `∫_0^1 Θ_t(x) · cos(2πxm) dx = (1/√t)·e^{−πm²/t}` with
  `Θ_t = GaussPeriodization.gauss_theta t` (the proof-free `tsum`), by dominated convergence
  (`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`; the partial sums are
  bounded by `2(1 − e^{−πt})⁻¹`, `gRp_bound`, `gLp_bound`) and uniqueness of limits. So the
  `m`-th cosine Fourier coefficient of the periodised Gaussian is `f̂_t(m)`. Nothing about the
  Fourier series of `Θ_t` converging (Rocq's P3) or `θ(1/t) = √t θ(t)` (P4) is in this file.

  TRANSCRIPTION. `RiemannInt (prT M)` is `∫ x in 0..1` (`RiemannInt.RiemannInt_eq`, every
  witness); `Un_cv` is `CoqReals.Un_cv` (`= Tendsto`, `CoqReals.Un_cv_iff`); `INR m` is the
  cast `(m : ℝ)`; `/ sqrt t` is `(√t)⁻¹`.

  FINDINGS. True as stated, not vacuous. Rocq "no new axioms"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodInt
import TDLean.Spectral.GaussScaledTransform

namespace TDLean.Spectral.GaussCoeffValue

open Real Filter Topology MeasureTheory
open TDLean.Spectral.GaussPeriodization (gTheta_partial gauss_theta gRp gLp gR gL gRp_bound
  gLp_bound tendsto_gTheta_partial)
open TDLean.Spectral.GaussPeriodCoeff (sg)

/-- The Rocq limit in `Tendsto` form over mathlib's interval integral. -/
theorem coeff_value_tendsto (t : ℝ) (m : ℕ) (ht : 0 < t) :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, gTheta_partial t x M * Real.cos (2 * π * x * m))
      atTop (𝓝 ((Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t)))) := by
  have hst := (GaussScaledTransform.scaled_transform_tendsto t m ht).comp
    (tendsto_add_atTop_nat 1)
  refine hst.congr fun M => ?_
  rw [← GaussPeriodInt.period_integral_integral]
  simp only [Function.comp, sg]

/-- ORACLE: spectral-theory/GaussCoeffValue.v : coeff_value.
For `t > 0`, `∫_0^1 gTheta_partial t x M · cos(2πxm) dx → (1/√t)·e^{−πm²/t}` as `M → ∞`,
for every family of Rocq integrability witnesses. -/
theorem coeff_value (t : ℝ) (m : ℕ) (ht : 0 < t)
    (prT : ∀ M : ℕ, RiemannInt.Riemann_integrable
      (fun x => gTheta_partial t x M * Real.cos (2 * π * x * m)) 0 1) :
    CoqReals.Un_cv (fun M => RiemannInt.RiemannInt (prT M))
      ((Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t))) := by
  rw [CoqReals.Un_cv_iff]
  refine (coeff_value_tendsto t m ht).congr fun M => ?_
  rw [RiemannInt.RiemannInt_eq]

/-! ## Beyond Rocq: the Fourier coefficient of the periodisation itself -/

theorem continuous_gTheta_partial (t : ℝ) (M : ℕ) : Continuous fun x => gTheta_partial t x M := by
  unfold gTheta_partial gRp gLp gR gL
  fun_prop

theorem gTheta_partial_nonneg (t x : ℝ) (M : ℕ) : 0 ≤ gTheta_partial t x M := by
  unfold gTheta_partial gRp gLp gR gL
  positivity

/-- **The cosine Fourier coefficients of the periodised Gaussian.** For `t > 0`, `m ∈ ℕ`:
`∫_0^1 Θ_t(x) cos(2πxm) dx = (1/√t)·e^{−πm²/t}`, with `Θ_t = gauss_theta t`. -/
theorem gauss_theta_cos_coeff (t : ℝ) (m : ℕ) (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, gauss_theta t x * Real.cos (2 * π * x * m)
      = (Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t)) := by
  set C := (1 - Real.exp (-(π * t)))⁻¹
  have hlim : Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1,
      gTheta_partial t x M * Real.cos (2 * π * x * m)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, gauss_theta t x * Real.cos (2 * π * x * m))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C)
      (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M => ?_)
      intervalIntegrable_const ?_
    · exact ((continuous_gTheta_partial t M).mul (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h0 := gTheta_partial_nonneg t x M
      have hR := gRp_bound t x M ht hx.1.le
      have hL := gLp_bound t x M ht hx.1.le hx.2
      rw [norm_mul, Real.norm_of_nonneg h0]
      have hc : ‖Real.cos (2 * π * x * m)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      calc gTheta_partial t x M * ‖Real.cos (2 * π * x * m)‖ ≤ gTheta_partial t x M * 1 :=
            mul_le_mul_of_nonneg_left hc h0
        _ ≤ 2 * C := by simp only [gTheta_partial, mul_one] at *; linarith
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact (tendsto_gTheta_partial t x ht hx.1.le hx.2).mul_const _
  exact tendsto_nhds_unique hlim (coeff_value_tendsto t m ht)

end TDLean.Spectral.GaussCoeffValue
