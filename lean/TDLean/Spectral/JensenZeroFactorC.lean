/-
  TDLean.Spectral.JensenZeroFactorC
  ORACLE: spectral-theory/JensenZeroFactorC.v

  WHAT IS PROVED. Both Rocq results.
  * `polar_exists`: every `(p, q)` is `Cmod (mkC p q) · (cos φ, sin φ)` for some `φ`.
  * `jensen_zero_factor_C`: for `0 < R` and a complex `w` with `|w| < R`,
    `∫_0^{2π} ln |R e^{it} − w| dt = 2π ln R`, for every Rocq Riemann-integrability witness.
  The Rocq route is kept: `ln |R e^{it} − w| = zfk R |w| (t − arg w)`
  (`log_norm_arc_sub_eq_zfk`), then `PeriodShift.int_period_shift` and
  `JensenZeroFactor.integral_zfk`.

  TRANSCRIPTION. Rocq's `arc` is `CPathIntegral.arc` (over `ℂ`, `= circleMap 0 R`), so `w` is a
  complex number and `Cmod`, `Cminus` are `‖·‖`, `-` (`Cmodulus.Cmod_eq_norm`);
  `jensen_zero_factor_C_rec` restates it for the record `C` through `toComplex`. Rocq's `ln` is
  `CoqReals.ln`, which equals `Real.log` on `[0, ∞)`, hence on every modulus. `RiemannInt pr`
  is `∫ t in 0..2π` (`RiemannInt.RiemannInt_eq`, every witness).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `polar_exists_arg`: the angle can be taken to be `Complex.arg (p + q i)`
    (`Complex.norm_mul_cos_arg`, `norm_mul_sin_arg`).
  * `jensen_zero_factor_C_closedBall`: the honest statement for `‖w‖ ≤ R` (boundary
    included), from mathlib's `circleAverage_log_norm_sub_const_of_mem_closedBall`.
  * `jensen_zero_factor_C_circleAverage`: `circleAverage (log ‖· − w‖) 0 R = log R`.

  FINDINGS. True as stated, not vacuous: a Rocq integrability witness exists for every
  `|w| < R` (`jensen_integrable`, the integrand is continuous). The hypothesis `0 < R` with
  `|w| < R` can be relaxed to `‖w‖ ≤ R` for the Lebesgue integral; at `‖w‖ = R` the integrand
  has a logarithmic singularity, so the Riemann form cannot be stated there.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenZeroFactor
import TDLean.Spectral.PeriodShift
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CSeries
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.ChebyshevPrime

namespace TDLean.Spectral.JensenZeroFactorC

open Real
open TDLean.Spectral.ComplexField (C toComplex)
open TDLean.Spectral.Cmodulus (Cmod Cmod_eq_norm)
open TDLean.Spectral.CPathIntegral (arc arc_eq_circleMap Cmod_arc)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.JensenZeroFactor (zfk zfk_eq_log_norm integral_zfk zfk_continuous)

/-- `Cmod (mkC p q) = ‖p + q i‖`. -/
theorem Cmod_mk (p q : ℝ) : Cmod (⟨p, q⟩ : C) = ‖(⟨p, q⟩ : ℂ)‖ := by
  rw [Cmod_eq_norm]; rfl

/-- The polar angle is mathlib's `Complex.arg`. -/
theorem polar_exists_arg (p q : ℝ) :
    p = Cmod (⟨p, q⟩ : C) * cos (Complex.arg ⟨p, q⟩)
      ∧ q = Cmod (⟨p, q⟩ : C) * sin (Complex.arg ⟨p, q⟩) := by
  rw [Cmod_mk, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact ⟨rfl, rfl⟩

/-- ORACLE: spectral-theory/JensenZeroFactorC.v : polar_exists.
Every `(p, q)` is `Cmod (mkC p q) · (cos φ, sin φ)` (take `φ = arg (p + q i)`). -/
theorem polar_exists (p q : ℝ) :
    ∃ phi : ℝ, p = Cmod (⟨p, q⟩ : C) * cos phi ∧ q = Cmod (⟨p, q⟩ : C) * sin phi :=
  ⟨_, polar_exists_arg p q⟩

/-- `CoqReals.ln` and `Real.log` agree on every modulus. -/
theorem coq_ln_norm (z : ℂ) : CoqReals.ln ‖z‖ = Real.log ‖z‖ := by
  rcases (norm_nonneg z).lt_or_eq with h | h
  · exact CoqReals.ln_of_pos h
  · rw [← h, CoqReals.ln_of_nonpos le_rfl, Real.log_zero]

/-- `arc R t = R e^{it}`. -/
theorem arc_eq_exp (Rr t : ℝ) : arc Rr t = (Rr : ℂ) * Complex.exp (t * Complex.I) := by
  rw [arc_eq_circleMap, circleMap, zero_add]

/-- **The Rocq rotation step**: `ln |R e^{it} − w| = zfk R |w| (t − arg w)`. -/
theorem log_norm_arc_sub_eq_zfk (Rr t : ℝ) (w : ℂ) :
    Real.log ‖arc Rr t - w‖ = zfk Rr ‖w‖ (t + -Complex.arg w) := by
  rw [zfk_eq_log_norm, arc_eq_exp]
  congr 1
  set φ := Complex.arg w
  have hw : w = (‖w‖ : ℂ) * Complex.exp (φ * Complex.I) := (Complex.norm_mul_exp_arg_mul_I w).symm
  have hn : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hsplit : (Rr : ℂ) * Complex.exp (t * Complex.I) - w
      = ((Rr : ℂ) * Complex.exp (((t + -φ : ℝ) : ℂ) * Complex.I) - (‖w‖ : ℂ))
        * Complex.exp (φ * Complex.I) := by
    conv_lhs => rw [hw]
    rw [sub_mul, mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [hsplit, norm_mul, hn, mul_one]

/-- The Rocq integrand is `t ↦ log ‖R e^{it} − w‖`. -/
theorem integrand_eq (Rr : ℝ) (w : ℂ) :
    (fun t => CoqReals.ln ‖arc Rr t - w‖) = fun t => zfk Rr ‖w‖ (t + -Complex.arg w) := by
  funext t; rw [coq_ln_norm, log_norm_arc_sub_eq_zfk]

/-- `jensen_zero_factor_C` over mathlib's integral, by the Rocq route. -/
theorem integral_jensen_zero_factor_C (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hlt : ‖w‖ < Rr) :
    ∫ t in (0 : ℝ)..2 * π, CoqReals.ln ‖arc Rr t - w‖ = 2 * π * Real.log Rr := by
  rw [integrand_eq]
  have hper : ∀ x, zfk Rr ‖w‖ (x + 2 * π) = zfk Rr ‖w‖ x := by
    intro x; simp only [zfk, cos_add_two_pi]
  rw [PeriodShift.int_period_shift _ _ (fun x => (zfk_continuous Rr ‖w‖ HR
      ⟨norm_nonneg w, Hlt⟩).continuousAt) hper]
  exact integral_zfk Rr ‖w‖ HR ⟨norm_nonneg w, Hlt⟩

/-- ORACLE: spectral-theory/JensenZeroFactorC.v : jensen_zero_factor_C.
**The Jensen factor of a complex zero**: `∫_0^{2π} ln |R e^{it} − w| dt = 2π ln R` for
`0 < R`, `|w| < R`, for every Riemann-integrability witness `pr`. -/
theorem jensen_zero_factor_C (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hlt : ‖w‖ < Rr)
    (pr : Riemann_integrable (fun t => CoqReals.ln ‖arc Rr t - w‖) 0 (2 * π)) :
    RiemannInt pr = 2 * π * Real.log Rr := by
  rw [RiemannInt_eq]; exact integral_jensen_zero_factor_C Rr w HR Hlt

/-- `jensen_zero_factor_C` for the record `C` and `Cmod`, through `toComplex`. -/
theorem jensen_zero_factor_C_rec (Rr : ℝ) (w : C) (HR : 0 < Rr) (Hlt : Cmod w < Rr)
    (pr : Riemann_integrable (fun t => CoqReals.ln ‖arc Rr t - toComplex w‖) 0 (2 * π)) :
    RiemannInt pr = 2 * π * Real.log Rr :=
  jensen_zero_factor_C Rr (toComplex w) HR (by rwa [← Cmod_eq_norm]) pr

/-- Non-vacuity: for `|w| < R` the integrand is continuous, so a Rocq witness exists. -/
noncomputable def jensen_integrable (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hlt : ‖w‖ < Rr) :
    Riemann_integrable (fun t => CoqReals.ln ‖arc Rr t - w‖) 0 (2 * π) := by
  rw [integrand_eq]
  exact RiemannSumGeneral.riemann_integrable_of_continuousOn
    (by positivity) (((zfk_continuous Rr ‖w‖ HR ⟨norm_nonneg w, Hlt⟩).comp
      (continuous_add_const _)).continuousOn)

/-- **The honest statement**: for `‖w‖ ≤ R` (boundary included),
`∫_0^{2π} log ‖arc R t − w‖ dt = 2π log R` (mathlib's circle average of `log ‖· − w‖`). -/
theorem jensen_zero_factor_C_closedBall (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hle : ‖w‖ ≤ Rr) :
    ∫ t in (0 : ℝ)..2 * π, Real.log ‖arc Rr t - w‖ = 2 * π * Real.log Rr := by
  simp_rw [arc_eq_exp]
  exact JensenZeroFactor.jensen_zero_factor_complex w Rr HR Hle

/-- The same as a circle average: `circleAverage (log ‖· − w‖) 0 R = log R` for `‖w‖ ≤ R`. -/
theorem jensen_zero_factor_C_circleAverage (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hle : ‖w‖ ≤ Rr) :
    circleAverage (fun z => Real.log ‖z - w‖) 0 Rr = Real.log Rr :=
  circleAverage_log_norm_sub_const_of_mem_closedBall
    (by rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos HR]; exact Hle)

end TDLean.Spectral.JensenZeroFactorC
