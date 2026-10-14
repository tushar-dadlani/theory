/-
  TDLean.Spectral.GaussScaledTransform

  ORACLE: spectral-theory/GaussScaledTransform.v

  WHAT IS PROVED. The scaled Gaussian cosine transform: for `t > 0`,
  `∫_{−N}^{N} e^{−πtx²} cos(2πxξ) dx → (1/√t) e^{−πξ²/t}` as `N → ∞` over the integers
  (`scaled_transform`). Rocq substitutes `u = √t·x` (`cov_local`) to reach `(1/√t)·Tpart(ξ/√t)`
  on `[−√t N, √t N]`, then uses `GaussScaledTail.Tpart_cv_all` and `fourier_self_dual`. The
  single Rocq theorem is ported.

  TRANSCRIPTION. `RiemannInt (pr N)` is `∫ x in -N..N` for every witness `pr`
  (`RiemannInt.RiemannInt_eq`); as in `GaussTransform`, the witness argument is dropped (the
  integrand is continuous). `Un_cv` is `CoqReals.Un_cv` (`= Tendsto`, `Un_cv_iff`).

  MATHLIB IDENTIFICATIONS.
  * `scaled_cosine_integral`: the full Lebesgue integral
    `∫ x : ℝ, e^{−πtx²} cos(2πxξ) = (√t)⁻¹ e^{−πξ²/t}`, by `integral_comp_mul_left`
    (`x ↦ √t·x`) and wave 9's `GaussTransform.F_transform_eq` (mathlib's Gaussian Fourier
    transform); `scaled_transform` is then `intervalIntegral_tendsto_integral`.
  * `scaled_cosine_integral_eq_F_transform`: the integral is `(√t)⁻¹ · F_transform (ξ/√t)`, the
    Rocq change of variables.
  * `fourier_scaled_gaussian`: the complex form, mathlib's `fourier_gaussian_pi` at `b = t`:
    `𝓕 (x ↦ e^{−πtx²}) ξ = t^{−1/2} e^{−πξ²/t}`.

  FINDINGS. True as stated; nothing vacuous. The Rocq header's "the f̂_t(k) that the
  periodization's Fourier coefficient reduces to" (Poisson summation, θ) is not in this file.
  Rocq "no new axioms"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussScaledTail
import TDLean.Spectral.GaussSelfDual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace TDLean.Spectral.GaussScaledTransform

open Real Filter Topology MeasureTheory FourierTransform
open TDLean.Spectral.GaussPiValue (exp_pi)
open TDLean.Spectral.GaussTransform (fcos F_transform F_transform_eq integrable_fcos)

/-- The scaled integrand is `fcos (ξ/√t)` at `√t·x`. -/
theorem integrand_eq (t xi : ℝ) (ht : 0 < t) (x : ℝ) :
    Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi)
      = fcos (xi / Real.sqrt t) (Real.sqrt t * x) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  simp only [fcos, exp_pi]
  have h1 : π * (Real.sqrt t * x) ^ 2 = π * t * x ^ 2 := by
    rw [mul_pow, sq (Real.sqrt t), hss]; ring
  have h2 : 2 * π * (Real.sqrt t * x) * (xi / Real.sqrt t) = 2 * π * x * xi := by
    field_simp
  rw [h1, h2]

/-- The scaled integrand is Lebesgue integrable (`t > 0`). -/
theorem integrable_scaled (t xi : ℝ) (ht : 0 < t) :
    Integrable fun x => Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi) := by
  have h := (integrable_fcos (xi / Real.sqrt t)).comp_mul_left'
    (Real.sqrt_pos.2 ht).ne'
  exact h.congr (Eventually.of_forall fun x => (integrand_eq t xi ht x).symm)

/-- Rocq's change of variables, on all of ℝ:
    `∫ e^{−πtx²} cos(2πxξ) = (√t)⁻¹ F(ξ/√t)`. -/
theorem scaled_cosine_integral_eq_F_transform (t xi : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi)
      = (Real.sqrt t)⁻¹ * F_transform (xi / Real.sqrt t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  simp_rw [integrand_eq t xi ht]
  rw [Measure.integral_comp_mul_left (fcos (xi / Real.sqrt t)) (Real.sqrt t),
    abs_of_pos (inv_pos.2 hs), smul_eq_mul, F_transform]

/-- **The scaled cosine transform** (Lebesgue form):
    `∫_ℝ e^{−πtx²} cos(2πxξ) dx = (√t)⁻¹ e^{−πξ²/t}` for `t > 0`. -/
theorem scaled_cosine_integral (t xi : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi)
      = (Real.sqrt t)⁻¹ * Real.exp (-(π * xi ^ 2 / t)) := by
  rw [scaled_cosine_integral_eq_F_transform t xi ht, F_transform_eq, exp_pi]
  congr 3
  rw [div_pow, Real.sq_sqrt ht.le]; ring

/-- `scaled_transform` in `Tendsto` form. -/
theorem scaled_transform_tendsto (t xi : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∫ x in -(N : ℝ)..N,
        Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi)) atTop
      (𝓝 ((Real.sqrt t)⁻¹ * Real.exp (-(π * xi ^ 2 / t)))) := by
  rw [← scaled_cosine_integral t xi ht]
  exact intervalIntegral_tendsto_integral (integrable_scaled t xi ht)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/GaussScaledTransform.v : scaled_transform.
    For `t > 0`: `∫_{−N}^{N} e^{−πtx²} cos(2πxξ) dx → (1/√t) e^{−πξ²/t}` over `N ∈ ℕ`
    (Rocq's `RiemannInt (pr N)` is this interval integral for every witness). -/
theorem scaled_transform (t xi : ℝ) (ht : 0 < t) :
    CoqReals.Un_cv (fun N : ℕ => ∫ x in -(N : ℝ)..N,
        Real.exp (-(π * t * x ^ 2)) * Real.cos (2 * π * x * xi))
      ((Real.sqrt t)⁻¹ * Real.exp (-(π * xi ^ 2 / t))) :=
  (CoqReals.Un_cv_iff _ _).2 (scaled_transform_tendsto t xi ht)

/-- The complex Fourier form (mathlib's `fourier_gaussian_pi` at `b = t`):
    `𝓕 (x ↦ e^{−πtx²}) ξ = t^{−1/2} e^{−πξ²/t}`. -/
theorem fourier_scaled_gaussian (t : ℝ) (ht : 0 < t) :
    (𝓕 fun x : ℝ => Complex.exp (-(π : ℂ) * t * x ^ 2))
      = fun ξ : ℝ => 1 / (t : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(π : ℂ) / t * ξ ^ 2) :=
  fourier_gaussian_pi (b := (t : ℂ)) (by simpa using ht)

end TDLean.Spectral.GaussScaledTransform
