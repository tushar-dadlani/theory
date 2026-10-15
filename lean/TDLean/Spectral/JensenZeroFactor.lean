/-
  TDLean.Spectral.JensenZeroFactor
  ORACLE: spectral-theory/JensenZeroFactor.v

  WHAT IS PROVED. For `0 < R` and `0 ≤ a < R`,
  `∫_0^{2π} ½ ln(R² − 2Ra cos θ + a²) dθ = 2π ln R` (`jensen_zero_factor`), i.e. the mean of
  `ln |R e^{iθ} − a|` over the circle of radius `R` is `ln R`: the contribution of one zero `a`
  to Jensen's formula. Rocq route (kept): factor out `R²` and apply
  `JensenIntegral.jensen_log_kernel_integral` at `r = a/R`. All 3 Rocq results and the
  definitions `zfk`, `zfk_int` are ported.

  TRANSCRIPTION. Rocq's `ln` is `Real.log`: the argument of `zfk` is `≥ 0` for all real
  arguments and both logarithms vanish at `0` (`zfk_eq_coq`). `continuity_pt` is
  `ContinuousAt`; `RiemannInt pr` is `∫ θ in 0..2π` (`RiemannInt.RiemannInt_eq`, every witness).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `zfk_eq_log_norm`: `zfk R a θ = log ‖R e^{iθ} − a‖` for all real `R, a, θ`.
  * `integral_log_norm_sub_eq_circleAverage`: `∫_0^{2π} log ‖R e^{iθ} − a‖ dθ =
    2π · circleAverage (log ‖· − a‖) 0 R`.
  * `jensen_zero_factor_complex`: the honest statement, for every complex `a` with
    `‖a‖ ≤ R` (boundary included), from mathlib's
    `circleAverage_log_norm_sub_const_of_mem_closedBall`.
  * `zero_free_mean_value`, `jensen_formula`: mathlib's zero-free mean value property and the
    full Jensen formula (`MeromorphicOn.circleAverage_log_norm`), restated.

  FINDINGS. True as stated, not vacuous. The hypothesis `0 ≤ a` is unnecessary and `a < R`
  may be relaxed to `‖a‖ ≤ R` for complex `a` (`jensen_zero_factor_complex`; at `‖a‖ = R` the
  integrand has a log singularity, so it is not Riemann-integrable and the Rocq form cannot
  even be stated). The Rocq header says the zero-free half of Jensen's formula needs a
  holomorphic logarithm "absent in the repo": it is in mathlib (via harmonicity of
  `log ‖g‖`), and so is the full Jensen formula, restated here as `jensen_formula`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenIntegral
import Mathlib.Analysis.Complex.JensenFormula

namespace TDLean.Spectral.JensenZeroFactor

open Real Filter Topology
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)
open TDLean.Spectral.JensenIntegral (kernel_pos jensen_log_kernel_integral' twoPI_nonneg)

/-- ORACLE (definition): spectral-theory/JensenZeroFactor.v : zfk.
`½ ln(R² − 2Ra cos θ + a²)`. -/
noncomputable def zfk (Rr a θ : ℝ) : ℝ := 2⁻¹ * Real.log (Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2)

/-- The argument of `zfk` is `(R cos θ − a)² + (R sin θ)² ≥ 0`. -/
theorem zfk_arg_eq (Rr a θ : ℝ) :
    Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2 = (Rr * cos θ - a) ^ 2 + (Rr * sin θ) ^ 2 := by
  have := sin_sq_add_cos_sq θ
  linear_combination (-Rr ^ 2) * this

/-- Rocq's `zfk` (with Rocq's `ln`) agrees with `zfk` for all real arguments. -/
theorem zfk_eq_coq (Rr a θ : ℝ) :
    zfk Rr a θ = 2⁻¹ * CoqReals.ln (Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2) := by
  have h0 : 0 ≤ Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2 := by rw [zfk_arg_eq]; positivity
  rcases h0.lt_or_eq with h | h
  · rw [zfk, CoqReals.ln_of_pos h]
  · rw [zfk, ← h, CoqReals.ln_of_nonpos le_rfl, Real.log_zero]

/-- ORACLE: spectral-theory/JensenZeroFactor.v : zfk_pos. -/
theorem zfk_pos (Rr a θ : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr) :
    0 < Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2 := by
  have h1 : 0 < (Rr - a) * (Rr - a) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ 2 * Rr * a * (1 - cos θ) := by
    have := cos_le_one θ
    have : 0 ≤ 1 - cos θ := by linarith
    have : 0 ≤ 2 * Rr * a := by nlinarith
    exact mul_nonneg this (by linarith)
  nlinarith

/-- ORACLE: spectral-theory/JensenZeroFactor.v : zfk_cont. -/
theorem zfk_cont (Rr a θ : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr) :
    ContinuousAt (zfk Rr a) θ :=
  continuousAt_const.mul (ContinuousAt.log (by fun_prop) (zfk_pos Rr a θ HR Ha).ne')

theorem zfk_continuous (Rr a : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr) :
    Continuous (zfk Rr a) :=
  continuous_iff_continuousAt.2 fun θ => zfk_cont Rr a θ HR Ha

/-- ORACLE (definition): spectral-theory/JensenZeroFactor.v : zfk_int. -/
noncomputable def zfk_int (Rr a : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr) :
    Riemann_integrable (zfk Rr a) 0 (2 * π) :=
  riemann_integrable_of_continuousOn twoPI_nonneg (zfk_continuous Rr a HR Ha).continuousOn

/-- The Rocq route over mathlib's integral: `∫_0^{2π} zfk R a = 2π ln R`. -/
theorem integral_zfk (Rr a : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr) :
    ∫ θ in (0 : ℝ)..2 * π, zfk Rr a θ = 2 * π * Real.log Rr := by
  have Har : 0 ≤ a / Rr ∧ a / Rr < 1 :=
    ⟨div_nonneg Ha.1 HR.le, (div_lt_one HR).2 Ha.2⟩
  have hk := jensen_log_kernel_integral' (a / Rr) Har
  have hpt : ∀ θ, zfk Rr a θ
      = Real.log Rr - -2⁻¹ * Real.log (1 - 2 * (a / Rr) * cos θ + (a / Rr) ^ 2) := by
    intro θ
    have HX := kernel_pos (a / Rr) θ Har
    have HR2 : 0 < Rr ^ 2 := by positivity
    have hsq : Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2
        = Rr ^ 2 * (1 - 2 * (a / Rr) * cos θ + (a / Rr) ^ 2) := by
      field_simp
    rw [zfk, hsq, Real.log_mul HR2.ne' HX.ne', Real.log_pow]
    push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((JensenIntegral.logker_continuous _ Har).intervalIntegrable _ _), hk,
    intervalIntegral.integral_const]
  simp

/-- ORACLE: spectral-theory/JensenZeroFactor.v : jensen_zero_factor.
**The Jensen contribution of one zero**: `∫_0^{2π} ½ ln(R² − 2Ra cos θ + a²) dθ = 2π ln R`
for `0 ≤ a < R`, for every Riemann-integrability witness. -/
theorem jensen_zero_factor (Rr a : ℝ) (HR : 0 < Rr) (Ha : 0 ≤ a ∧ a < Rr)
    (pr : Riemann_integrable (zfk Rr a) 0 (2 * π)) :
    RiemannInt pr = 2 * π * Real.log Rr := by
  rw [RiemannInt_eq]; exact integral_zfk Rr a HR Ha

/-! ## Beyond Rocq: mathlib's circle average and Jensen's formula -/

/-- `zfk R a θ = log ‖R e^{iθ} − a‖` for all real `R, a, θ`. -/
theorem zfk_eq_log_norm (Rr a θ : ℝ) :
    zfk Rr a θ = Real.log ‖(Rr : ℂ) * Complex.exp (θ * Complex.I) - a‖ := by
  have hn : ‖(Rr : ℂ) * Complex.exp (θ * Complex.I) - a‖
      = Real.sqrt (Rr ^ 2 - 2 * Rr * a * cos θ + a ^ 2) := by
    rw [Complex.norm_def, zfk_arg_eq, Complex.normSq_apply]
    congr 1
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hn, Real.log_sqrt (by rw [zfk_arg_eq]; positivity), zfk]; ring

/-- `∫_0^{2π} log ‖R e^{iθ} − a‖ dθ = 2π · circleAverage (log ‖· − a‖) 0 R`. -/
theorem integral_log_norm_sub_eq_circleAverage (a : ℂ) (R : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖(R : ℂ) * Complex.exp (θ * Complex.I) - a‖
      = 2 * π * circleAverage (fun z => Real.log ‖z - a‖) 0 R := by
  rw [circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp [circleMap]

/-- **The honest zero factor**: `∫_0^{2π} log ‖R e^{iθ} − a‖ dθ = 2π log R` for every complex
`a` with `‖a‖ ≤ R` (mathlib's `circleAverage_log_norm_sub_const_of_mem_closedBall`). -/
theorem jensen_zero_factor_complex (a : ℂ) (R : ℝ) (hR : 0 < R) (ha : ‖a‖ ≤ R) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖(R : ℂ) * Complex.exp (θ * Complex.I) - a‖
      = 2 * π * Real.log R := by
  rw [integral_log_norm_sub_eq_circleAverage,
    circleAverage_log_norm_sub_const_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR]; exact ha)]

/-- `jensen_zero_factor` recovered from the complex statement (real `a`, `|a| ≤ R`). -/
theorem integral_zfk_of_abs_le (Rr a : ℝ) (HR : 0 < Rr) (Ha : |a| ≤ Rr) :
    ∫ θ in (0 : ℝ)..2 * π, zfk Rr a θ = 2 * π * Real.log Rr := by
  simp_rw [zfk_eq_log_norm]
  exact jensen_zero_factor_complex (a : ℂ) Rr HR (by rwa [Complex.norm_real, Real.norm_eq_abs])

/-- The zero-free half of Jensen's formula (mathlib): for `g` analytic and zero-free on the
closed disc, the circle average of `log ‖g‖` is `log ‖g c‖`. -/
theorem zero_free_mean_value {R : ℝ} {c : ℂ} {g : ℂ → ℂ}
    (h₁g : AnalyticOnNhd ℂ g (Metric.closedBall c |R|))
    (h₂g : ∀ u ∈ Metric.closedBall c |R|, g u ≠ 0) :
    circleAverage (fun z => Real.log ‖g z‖) c R = Real.log ‖g c‖ :=
  h₁g.circleAverage_log_norm_of_ne_zero h₂g

/-- Jensen's formula (mathlib's `MeromorphicOn.circleAverage_log_norm`), restated. -/
theorem jensen_formula {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hR : R ≠ 0)
    (h₁f : MeromorphicOn f (Metric.closedBall c |R|)) :
    circleAverage (fun z => Real.log ‖f z‖) c R
      = ∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹)
        + MeromorphicOn.divisor f (Metric.closedBall c |R|) c * Real.log R
        + Real.log ‖meromorphicTrailingCoeffAt f c‖ :=
  MeromorphicOn.circleAverage_log_norm hR h₁f

end TDLean.Spectral.JensenZeroFactor
