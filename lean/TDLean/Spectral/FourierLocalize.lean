/-
  TDLean.Spectral.FourierLocalize

  ORACLE: spectral-theory/FourierLocalize.v

  WHAT IS PROVED. All 15 Rocq lemmas/theorems and the 4 definitions. For continuous
  `f : ℝ → ℝ`:
  * the sine companion of `DirichletIntegral.cos_int_0`: `∫_{−π}^{π} sin(kt) dt = 0`
    (`sin_int_0`, via the `C¹` antiderivative `sinprim k = −cos(k·)/k`, `sinprim_deriv`,
    `sinprim_val`); NOTE: this holds for every `k`, including `k = 0` (odd integrand);
  * every shifted mode has zero mean, `∫_{−π}^{π} cos(k(x−y)) dy = 0` for `k ≥ 1`
    (`kernel_shift_mode`), hence the **kernel normalisation**
    `∫_{−π}^{π} D_N(x−y) dy = 2π` (`kernel_shift_integral`);
  * the **localisation identity** (`localization_identity`):
    `(1/2π) ∫_{−π}^{π} (f(y) − f(x)) D_N(x−y) dy = S_N f(x) − f(x)`.
  The continuity lemmas (`cont_*`) and witnesses (`RIc`, `sin_RI`, `ri_*`) are ported one by one.

  TRANSCRIPTION. As in `FourierKernelRep`: Rocq's `continuity` is `Continuous`,
  `Riemann_integrable`/`RiemannInt` are `RiemannInt.Riemann_integrable`/`RiemannInt`
  (witness-independent, `RiemannInt_eq`), `C1_fun`/`mkC1` is `FourierRL.C1_fun`
  (`C1_fun.ofContDiff`), `Dsum`, `SN` as in `DirichletKernel`, `FourierKernelRep`; `INR k` is
  `(k : ℝ)`; the section variables `f`, `Cf` are explicit arguments.

  BEYOND ROCQ (mathlib integrals). `kernel_shift_integral_mathlib`:
  `∫ y in −π..π, D_N(x−y) = 2π` with no witness; `localization_identity_integral`: the
  identity with mathlib's interval integral and the Fourier coefficients written out;
  `kernel_shift_integral_DK`: the same normalisation for the complex kernel
  `DK N t = Σ_{k=−N}^{N} e^{ikt}`.

  FINDINGS. All true as stated, none vacuous. `sin_int_0`'s hypothesis `INR k ≠ 0` is not
  needed (`sin_int_0_all`). `kernel_shift_integral` holds for every `x`, without periodicity
  (as the Rocq header says, mode by mode). The header's F3 conclusion `S_N f(x) → f(x)` is not
  proved in this file (only the identity it starts from). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierKernelRep

namespace TDLean.Spectral.FourierLocalize

open Real
open TDLean.Spectral.FourierRL (C1_fun cos_lam_deriv cos_lam_cont sin_lam_cont)
open TDLean.Spectral.DirichletKernel (Rsum Dsum Dsum_S)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)
open TDLean.Spectral.DirichletIntegral (Dsum_continuous cos_int_0 cos_RI INR_S_neq_0
  integral_cos_mul)
open TDLean.Spectral.FourierKernelRep (SN KN ri_fD kernel_representation KN_eq)

/-- ORACLE: spectral-theory/FourierLocalize.v : RIc.
A continuous function is Riemann integrable on `[−π, π]` (the witness). -/
noncomputable def RIc (g : ℝ → ℝ) (Cg : Continuous g) : Riemann_integrable g (-π) π :=
  riemann_integrable_of_continuousOn (by linarith [pi_pos]) Cg.continuousOn

/-! ## The sine companion of `cos_int_0` -/

/-- ORACLE: spectral-theory/FourierLocalize.v : sinprim_deriv.
`d/dt (−(1/k) cos(kt)) = sin(kt)` for `k ≠ 0`. -/
theorem sinprim_deriv (k : ℕ) (t : ℝ) (Hk : (k : ℝ) ≠ 0) :
    HasDerivAt (fun x => -(k : ℝ)⁻¹ * cos (k * x)) (sin (k * t)) t := by
  have h := (cos_lam_deriv k t).const_mul (-(k : ℝ)⁻¹)
  convert h using 1
  field_simp

/-- The antiderivative `t ↦ −cos(kt)/k` is `C¹`. -/
theorem sinprim_contDiff (k : ℕ) : ContDiff ℝ 1 fun t : ℝ => -(k : ℝ)⁻¹ * cos (k * t) := by
  fun_prop

/-- ORACLE: spectral-theory/FourierLocalize.v : sinprim.
The antiderivative `−(1/k)·cos(kt)` as a `C¹` function. -/
noncomputable def sinprim (k : ℕ) (_Hk : (k : ℝ) ≠ 0) : C1_fun :=
  C1_fun.ofContDiff _ (sinprim_contDiff k)

/-- ORACLE: spectral-theory/FourierLocalize.v : sinprim_val. -/
theorem sinprim_val (k : ℕ) (Hk : (k : ℝ) ≠ 0) (t : ℝ) :
    (sinprim k Hk).c1 t = -(k : ℝ)⁻¹ * cos (k * t) := rfl

/-- `∫_{−π}^{π} sin(kt) dt = 0` for every `k` (odd integrand). -/
theorem integral_sin_mul (k : ℕ) : ∫ t in -π..π, sin (k * t) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π) fun t => sin (k * t)
  simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at h
  linarith

/-- ORACLE: spectral-theory/FourierLocalize.v : sin_int_0.
`∫_{−π}^{π} sin(kt) dt = 0` for `k ≥ 1`, for every Riemann-integrability witness. -/
theorem sin_int_0 (k : ℕ) (_Hk : (k : ℝ) ≠ 0)
    (pr : Riemann_integrable (fun t => sin (k * t)) (-π) π) : RiemannInt pr = 0 := by
  rw [RiemannInt_eq, integral_sin_mul]

/-- `sin_int_0` along the Rocq route: FTC with the antiderivative `sinprim`. -/
theorem sin_int_0_FTC (k : ℕ) (Hk : (k : ℝ) ≠ 0) :
    ∫ t in -π..π, sin (k * t) = (sinprim k Hk).c1 π - (sinprim k Hk).c1 (-π) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => sinprim_deriv k t Hk)
    ((sin_lam_cont k).intervalIntegrable _ _)]
  rfl

/-- `sin_int_0` without the hypothesis `k ≠ 0`. -/
theorem sin_int_0_all (k : ℕ) (pr : Riemann_integrable (fun t => sin (k * t)) (-π) π) :
    RiemannInt pr = 0 := by
  rw [RiemannInt_eq, integral_sin_mul]

/-- ORACLE: spectral-theory/FourierLocalize.v : sin_RI. -/
noncomputable def sin_RI (k : ℕ) : Riemann_integrable (fun t => sin (k * t)) (-π) π :=
  RIc _ (sin_lam_cont k)

/-! ## Continuity of the shifted kernel -/

/-- ORACLE: spectral-theory/FourierLocalize.v : cont_sub. -/
theorem cont_sub (x : ℝ) : Continuous fun y : ℝ => x - y := continuous_const.sub continuous_id

/-- ORACLE: spectral-theory/FourierLocalize.v : cont_coskxy. -/
theorem cont_coskxy (k : ℕ) (x : ℝ) : Continuous fun y : ℝ => cos (k * (x - y)) := by
  fun_prop

/-- ORACLE: spectral-theory/FourierLocalize.v : cont_Dshift. -/
theorem cont_Dshift (N : ℕ) (x : ℝ) : Continuous fun y => Dsum N (x - y) :=
  (Dsum_continuous N).comp (cont_sub x)

/-- ORACLE: spectral-theory/FourierLocalize.v : cont_ccos. -/
theorem cont_ccos (k : ℕ) (x : ℝ) : Continuous fun y : ℝ => cos (k * x) * cos (k * y) :=
  continuous_const.mul (cos_lam_cont _)

/-- ORACLE: spectral-theory/FourierLocalize.v : cont_ssin. -/
theorem cont_ssin (k : ℕ) (x : ℝ) : Continuous fun y : ℝ => sin (k * x) * sin (k * y) :=
  continuous_const.mul (sin_lam_cont _)

/-- ORACLE (definition): spectral-theory/FourierLocalize.v : ri_coskxy. -/
noncomputable def ri_coskxy (k : ℕ) (x : ℝ) :
    Riemann_integrable (fun y => cos (k * (x - y))) (-π) π :=
  RIc _ (cont_coskxy k x)

/-- ORACLE (definition): spectral-theory/FourierLocalize.v : ri_Dshift. -/
noncomputable def ri_Dshift (N : ℕ) (x : ℝ) :
    Riemann_integrable (fun y => Dsum N (x - y)) (-π) π :=
  RIc _ (cont_Dshift N x)

/-! ## Every shifted non-constant mode has zero mean -/

/-- `∫_{−π}^{π} cos(k(x−y)) dy = 0` for `k ≠ 0`, as a mathlib integral. -/
theorem integral_coskxy (k : ℕ) (x : ℝ) (Hk : (k : ℝ) ≠ 0) :
    ∫ y in -π..π, cos (k * (x - y)) = 0 := by
  have e : (fun y : ℝ => cos (k * (x - y)))
      = fun y => cos (k * x) * cos (k * y) + sin (k * x) * sin (k * y) := by
    funext y; rw [mul_sub, cos_sub]
  rw [e, intervalIntegral.integral_add ((cont_ccos k x).intervalIntegrable _ _)
    ((cont_ssin k x).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_mul k Hk, integral_sin_mul]
  ring

/-- ORACLE: spectral-theory/FourierLocalize.v : kernel_shift_mode.
`∫_{−π}^{π} cos(k(x−y)) dy = 0` for `k ≥ 1`. -/
theorem kernel_shift_mode (k : ℕ) (x : ℝ) (Hk : (k : ℝ) ≠ 0) :
    RiemannInt (ri_coskxy k x) = 0 := by
  rw [RiemannInt_eq, integral_coskxy k x Hk]

/-! ## The kernel normalisation -/

/-- **`∫_{−π}^{π} D_N(x−y) dy = 2π`** as a mathlib interval integral, every `x`. -/
theorem kernel_shift_integral_mathlib (N : ℕ) (x : ℝ) :
    ∫ y in -π..π, Dsum N (x - y) = 2 * π := by
  induction N with
  | zero =>
    simp only [Dsum, Rsum, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  | succ N ih =>
    have e : (fun y => Dsum (N + 1) (x - y))
        = fun y => Dsum N (x - y) + 2 * cos (((N + 1 : ℕ) : ℝ) * (x - y)) := by
      funext y; exact Dsum_S N (x - y)
    rw [e, intervalIntegral.integral_add ((cont_Dshift N x).intervalIntegrable _ _)
      (((cont_coskxy _ x).const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_coskxy _ x (INR_S_neq_0 N), ih]
    ring

/-- ORACLE: spectral-theory/FourierLocalize.v : kernel_shift_integral.
**The kernel normalisation** `∫_{−π}^{π} D_N(x−y) dy = 2π`. -/
theorem kernel_shift_integral (N : ℕ) (x : ℝ) : RiemannInt (ri_Dshift N x) = 2 * π := by
  rw [RiemannInt_eq, kernel_shift_integral_mathlib]

/-- The normalisation for the complex kernel `DK N t = Σ_{k=−N}^{N} e^{ikt}`. -/
theorem kernel_shift_integral_DK (N : ℕ) (x : ℝ) :
    ∫ y in -π..π, DirichletKernel.DK N (x - y) = 2 * π := by
  simp_rw [DirichletKernel.DK_eq_Dsum]
  rw [intervalIntegral.integral_ofReal, kernel_shift_integral_mathlib]
  push_cast; ring

/-! ## The localisation identity -/

section Localize

variable (f : ℝ → ℝ) (Cf : Continuous f)

include Cf in
/-- ORACLE: spectral-theory/FourierLocalize.v : cont_diffD. -/
theorem cont_diffD (N : ℕ) (x : ℝ) : Continuous fun y => (f y - f x) * Dsum N (x - y) :=
  (Cf.sub continuous_const).mul (cont_Dshift N x)

include Cf in
theorem cont_fD' (N : ℕ) (x : ℝ) : Continuous fun y => f y * Dsum N (x - y) :=
  Cf.mul (cont_Dshift N x)

theorem cont_cD (c : ℝ) (N : ℕ) (x : ℝ) : Continuous fun y => c * Dsum N (x - y) :=
  continuous_const.mul (cont_Dshift N x)

/-- ORACLE (definition): spectral-theory/FourierLocalize.v : ri_diffD. -/
noncomputable def ri_diffD (N : ℕ) (x : ℝ) :
    Riemann_integrable (fun y => (f y - f x) * Dsum N (x - y)) (-π) π :=
  RIc _ (cont_diffD f Cf N x)

/-- ORACLE: spectral-theory/FourierLocalize.v : localization_identity.
**`(1/2π) ∫_{−π}^{π} (f(y) − f(x)) D_N(x−y) dy = S_N f(x) − f(x)`** for continuous `f`. -/
theorem localization_identity (N : ℕ) (x : ℝ) :
    (2 * π)⁻¹ * RiemannInt (ri_diffD f Cf N x) = SN f Cf N x - f x := by
  have hpi : π ≠ 0 := pi_pos.ne'
  rw [kernel_representation, KN_eq, RiemannInt_eq]
  have e : (fun y => (f y - f x) * Dsum N (x - y))
      = fun y => f y * Dsum N (x - y) + (-f x) * Dsum N (x - y) := by
    funext y; ring
  rw [e, intervalIntegral.integral_add
    ((cont_fD' f Cf N x).intervalIntegrable _ _)
    ((cont_cD (-f x) N x).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, kernel_shift_integral_mathlib]
  field_simp
  ring

include Cf in
/-- **The localisation identity over mathlib's integral** (beyond Rocq): with the Fourier
coefficients written out,
`a₀/2 + Σ_{k=1}^{N} (a_k cos kx + b_k sin kx) − f(x) = (2π)⁻¹ ∫ (f(y) − f(x)) D_N(x−y) dy`. -/
theorem localization_identity_integral (N : ℕ) (x : ℝ) :
    (π⁻¹ * ∫ y in -π..π, f y) / 2 + ∑ k ∈ Finset.Icc 1 N,
        ((π⁻¹ * ∫ y in -π..π, f y * cos (k * y)) * cos (k * x)
          + (π⁻¹ * ∫ y in -π..π, f y * sin (k * y)) * sin (k * x)) - f x
      = (2 * π)⁻¹ * ∫ y in -π..π, (f y - f x) * Dsum N (x - y) := by
  rw [FourierKernelRep.kernel_representation_integral f Cf, ← KN_eq f Cf,
    ← kernel_representation, ← localization_identity f Cf, RiemannInt_eq]

end Localize

end TDLean.Spectral.FourierLocalize
