/-
  TDLean.Spectral.GaussFourier

  ORACLE: spectral-theory/GaussFourier.v

  WHAT IS PROVED. The ODE-uniqueness step towards the self-duality of the Gaussian:
  * `null_deriv_const`: a function with derivative `0` everywhere is constant;
  * `gaussian_ode_unique`: if `F' = −2πξ·F` on ℝ and `F(0) = 1`, then `F(ξ) = e^{−πξ²}`;
  * `fourier_base`: `e^{−πx²}·cos(2πx·0) = e^{−πx²}` (the `ξ = 0` slice).
  All 3 Rocq results are ported. Rocq does not prove that the cosine transform satisfies the ODE
  (its "honest boundary": differentiation under the improper integral).

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`); `PI` is
  `Real.pi`; `exp_pi` is `GaussPiValue.exp_pi`.

  MATHLIB IDENTIFICATIONS. `null_deriv_const` is `is_const_of_deriv_eq_zero`. The Rocq wall is
  closed by mathlib (`Analysis.SpecialFunctions.Gaussian.FourierTransform`, not the banned
  `PoissonSummation`):
  * `fourier_exp_pi`: `𝓕 (x ↦ e^{−πx²}) = (ξ ↦ e^{−πξ²})` (`fourier_gaussian_pi`, `b = 1`);
  * `cosine_transform_exp_pi`: `∫ e^{−πx²} cos(2πxξ) dx = e^{−πξ²}` (real part of
    `fourierIntegral_gaussian`), the transform `F` of the Rocq header;
  * `cosine_transform_ode`: that `F` satisfies the Rocq hypotheses `F' = −2πξF`, `F(0) = 1`,
    so `gaussian_ode_unique` applies to it (`cosine_transform_eq_via_ode`).

  FINDINGS. All true as stated; nothing vacuous. The analytic input the Rocq header calls "the
  one genuinely library-scale gap" is supplied here by mathlib (contour shift, not
  differentiation under the integral). Rocq "no new axioms (classical Reals only)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPiValue
import TDLean.Spectral.GaussDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace TDLean.Spectral.GaussFourier

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue FourierTransform

/-- ORACLE: spectral-theory/GaussFourier.v : null_deriv_const. -/
theorem null_deriv_const (G : ℝ → ℝ) (hG : ∀ x, HasDerivAt G 0 x) (x : ℝ) : G x = G 0 :=
  is_const_of_deriv_eq_zero (fun y => (hG y).differentiableAt) (fun y => (hG y).deriv) x 0

/-- ORACLE: spectral-theory/GaussFourier.v : gaussian_ode_unique.
`F' = −2πξ·F`, `F(0) = 1` ⇒ `F(ξ) = e^{−πξ²}`. -/
theorem gaussian_ode_unique (F : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (-(2 * π * x) * F x) x)
    (h0 : F 0 = 1) (x : ℝ) : F x = Real.exp (-(π * x ^ 2)) := by
  have hG : ∀ y, HasDerivAt (fun z => F z * Real.exp (π * z ^ 2)) 0 y := by
    intro y
    have hin : HasDerivAt (fun z : ℝ => π * z ^ 2) (2 * π * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul π using 1; push_cast; ring
    convert (hF y).mul hin.exp using 1; ring
  have hc := null_deriv_const _ hG x
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one] at hc
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left hc

/-- `gaussian_ode_unique` with Rocq's `derivable_pt_lim`. -/
theorem gaussian_ode_unique_coq (F : ℝ → ℝ)
    (hF : ∀ x, CoqReals.derivable_pt_lim F x (-(2 * π * x) * F x)) (h0 : F 0 = 1) (x : ℝ) :
    F x = Real.exp (-(π * x ^ 2)) :=
  gaussian_ode_unique F (fun y => (CoqReals.derivable_pt_lim_iff _ _ _).1 (hF y)) h0 x

/-- ORACLE: spectral-theory/GaussFourier.v : fourier_base. -/
theorem fourier_base (x : ℝ) : Real.exp (-(π * x ^ 2)) * Real.cos (2 * π * x * 0) = exp_pi x := by
  rw [mul_zero, Real.cos_zero, mul_one]; rfl

/-! ## mathlib: the Fourier transform of the Gaussian -/

/-- `𝓕 (x ↦ e^{−πx²}) = (ξ ↦ e^{−πξ²})` (mathlib's `fourier_gaussian_pi` at `b = 1`). -/
theorem fourier_exp_pi : (𝓕 fun x : ℝ => (exp_pi x : ℂ)) = fun ξ => (exp_pi ξ : ℂ) := by
  have h := fourier_gaussian_pi (b := 1) (by simp)
  simp only [mul_one, Complex.one_cpow, div_one, one_mul] at h
  have e : ∀ y : ℝ, (exp_pi y : ℂ) = Complex.exp (-(π : ℂ) * (y : ℂ) ^ 2) := fun y => by
    simp [exp_pi, Complex.ofReal_exp]
  simp only [e]
  exact h

/-- The cosine transform of the Gaussian: `∫ e^{−πx²} cos(2πxξ) dx = e^{−πξ²}`. -/
theorem cosine_transform_exp_pi (ξ : ℝ) :
    ∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * ξ) = exp_pi ξ := by
  have hpi : (0 : ℝ) < (π : ℂ).re := by simpa using pi_pos
  have h := fourierIntegral_gaussian hpi (2 * π * ξ)
  have hval : ((π : ℂ) / π) ^ (1 / 2 : ℂ) * Complex.exp (-(2 * π * ξ : ℂ) ^ 2 / (4 * π))
      = (exp_pi ξ : ℂ) := by
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    rw [div_self hpi0, Complex.one_cpow, one_mul, exp_pi, Complex.ofReal_exp]
    congr 1
    field_simp
    push_cast; ring
  rw [hval] at h
  have hint : Integrable fun x : ℝ =>
      Complex.exp (Complex.I * (2 * π * ξ) * x) * Complex.exp (-(π : ℂ) * x ^ 2) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' (by rw [← exp_pi] at *; exact h.symm)
  have hre := congrArg Complex.re h
  have hir := integral_re hint
  simp only [RCLike.re_to_complex] at hir
  have key := hir.trans hre
  simp only [Complex.ofReal_re] at key
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) = (exp_pi x : ℂ) := by
    simp [exp_pi, Complex.ofReal_exp]
  have e2 : Complex.I * (2 * π * ξ) * x = ((2 * π * x * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [e1, e2, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
  ring

/-- The cosine transform satisfies the Rocq hypotheses: `F' = −2πξ·F` and `F(0) = 1`. -/
theorem cosine_transform_ode :
    (∀ ξ, HasDerivAt (fun η => ∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * η))
      (-(2 * π * ξ) * ∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * ξ)) ξ) ∧
    (∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * 0)) = 1 := by
  simp only [cosine_transform_exp_pi]
  exact ⟨GaussDeriv.dexp_pi, by simp [exp_pi]⟩

/-- So `gaussian_ode_unique` applies to the transform (a consistency check of the Rocq
strategy). -/
theorem cosine_transform_eq_via_ode (ξ : ℝ) :
    ∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * ξ) = Real.exp (-(π * ξ ^ 2)) :=
  gaussian_ode_unique _ cosine_transform_ode.1 cosine_transform_ode.2 ξ

end TDLean.Spectral.GaussFourier
