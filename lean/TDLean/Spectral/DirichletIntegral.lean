/-
  TDLean.Spectral.DirichletIntegral

  ORACLE: spectral-theory/DirichletIntegral.v

  WHAT IS PROVED. All eleven Rocq results and the definition `cosprim`. The file is the
  normalisation of the Dirichlet KERNEL, not the improper Dirichlet integral
  `∫₀^∞ sin x / x dx = π/2` (which appears neither in the Rocq file nor here):
  * `sin_nPI`: `sin(nπ) = 0` (mathlib `Real.sin_nat_mul_pi`);
  * `sin_lam_deriv`, `cosprim_deriv`, `cosprim`, `cosprim_val`: `t ↦ sin(kt)/k` is a `C¹`
    antiderivative of `cos(kt)` (`k ≠ 0`);
  * `cos_int_0`: `∫_{−π}^{π} cos(kt) dt = 0` for `k ≥ 1` (FTC);
  * `Rcossum_cont`, `Dsum_cont`, `Dsum_RI`, `cos_RI`: the kernel `Dsum N` and `cos(k·)` are
    continuous, hence Rocq-Riemann integrable on `[−π, π]`;
  * `dirichlet_integral`: `∫_{−π}^{π} D_N = 2π`, `D_N(t) = 1 + 2 Σ_{k=1}^{N} cos(kt)`
    (`DirichletKernel.Dsum`), by induction on `N` (`Dsum_S`).

  TRANSCRIPTION. `RiemannInt pr` is `∫ x in a..b` for every witness
  (`RiemannInt.RiemannInt_eq`); witnesses are built from continuity
  (`RiemannSumGeneral.riemann_integrable_of_continuousOn`, Rocq's
  `continuity_implies_RiemannInt`). `C1_fun` is `FourierRL.C1_fun` (`= ContDiff ℝ 1`);
  `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `ContinuousAt`, `INR k` is `(k : ℝ)`.

  MATHLIB IDENTIFICATIONS. `cos_int_0_mathlib`: `∫_{−π}^{π} cos(kt) dt = 0` for every real
  `k = n ≠ 0` from `integral_cos` and `intervalIntegral.integral_comp_mul_left`;
  `dirichlet_integral_mathlib`: `∫_{−π}^{π} Dsum N = 2π` as a mathlib interval integral, and
  `dirichlet_integral_normalised`: `(2π)⁻¹ ∫_{−π}^{π} Dsum N = 1`; `DK_integral`: the complex
  kernel `DK N t = Σ_{k=−N}^{N} fourier k t` (wave 15 `DirichletKernel.DK_eq_fourier`) also
  integrates to `2π`.

  FINDINGS. All true as stated, none vacuous. `cos_int_0`'s hypothesis `INR k ≠ 0` is
  `k ≠ 0`; the conclusion holds for every witness `pr` (as in Rocq). The name says
  "Dirichlet integral" but the content is the kernel normalisation `(1/2π)∫ D_N = 1`; the
  improper integral `∫₀^∞ sin x/x = π/2` is stated nowhere in this file (and the pinned mathlib
  has no lemma for it: no `integral_sin_div_x`/`tendsto_integral_sin_div`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierRL
import TDLean.Spectral.DirichletKernel
import TDLean.Spectral.RiemannSumGeneral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.DirichletIntegral

open Real Set Finset
open TDLean.Spectral.FourierRL (C1_fun lam_mult_deriv cos_lam_cont)
open TDLean.Spectral.DirichletKernel (Rsum Dsum Dsum_S)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)

/-- ORACLE: spectral-theory/DirichletIntegral.v : sin_nPI. `sin(nπ) = 0`. -/
theorem sin_nPI (n : ℕ) : sin (n * π) = 0 := Real.sin_nat_mul_pi n

/-- ORACLE: spectral-theory/DirichletIntegral.v : sin_lam_deriv.
`d/dt sin(λt) = cos(λt)·λ`. -/
theorem sin_lam_deriv (lam t : ℝ) :
    HasDerivAt (fun x => sin (lam * x)) (cos (lam * t) * lam) t :=
  (Real.hasDerivAt_sin (lam * t)).comp t (lam_mult_deriv lam t)

/-- ORACLE: spectral-theory/DirichletIntegral.v : cosprim_deriv.
`d/dt (1/k)·sin(kt) = cos(kt)` for `k ≠ 0`. -/
theorem cosprim_deriv (k : ℕ) (t : ℝ) (Hk : (k : ℝ) ≠ 0) :
    HasDerivAt (fun x => (k : ℝ)⁻¹ * sin (k * x)) (cos (k * t)) t := by
  have h := (sin_lam_deriv k t).const_mul (k : ℝ)⁻¹
  convert h using 1
  field_simp

/-- The antiderivative `t ↦ sin(kt)/k` is `C¹`. -/
theorem cosprim_contDiff (k : ℕ) : ContDiff ℝ 1 fun t : ℝ => (k : ℝ)⁻¹ * sin (k * t) := by
  fun_prop

/-- ORACLE: spectral-theory/DirichletIntegral.v : cosprim.
The antiderivative `(1/k)·sin(kt)` as a `C¹` function. -/
noncomputable def cosprim (k : ℕ) (_Hk : (k : ℝ) ≠ 0) : C1_fun :=
  C1_fun.ofContDiff _ (cosprim_contDiff k)

/-- ORACLE: spectral-theory/DirichletIntegral.v : cosprim_val. -/
theorem cosprim_val (k : ℕ) (Hk : (k : ℝ) ≠ 0) (t : ℝ) :
    (cosprim k Hk).c1 t = (k : ℝ)⁻¹ * sin (k * t) := rfl

/-- The derivative of `cosprim` is `cos(k·)`. -/
theorem deriv_cosprim (k : ℕ) (Hk : (k : ℝ) ≠ 0) (t : ℝ) :
    deriv (cosprim k Hk).c1 t = cos (k * t) :=
  (cosprim_deriv k t Hk).deriv

/-- `∫_{−π}^{π} cos(kt) dt = 0` for `k ≠ 0`, as a mathlib interval integral (FTC). -/
theorem integral_cos_mul (k : ℕ) (Hk : (k : ℝ) ≠ 0) :
    ∫ t in -π..π, cos (k * t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cosprim_deriv k t Hk)
    ((cos_lam_cont k).intervalIntegrable _ _)]
  simp only [mul_neg, Real.sin_neg, sin_nPI]
  ring

/-- ORACLE: spectral-theory/DirichletIntegral.v : cos_int_0.
`∫_{−π}^{π} cos(kt) dt = 0` for `k ≥ 1`, for every Riemann-integrability witness. -/
theorem cos_int_0 (k : ℕ) (Hk : (k : ℝ) ≠ 0)
    (pr : Riemann_integrable (fun t => cos (k * t)) (-π) π) : RiemannInt pr = 0 := by
  rw [RiemannInt_eq, integral_cos_mul k Hk]

/-- `cos_int_0` from mathlib's `integral_cos` and the substitution `u = kt`. -/
theorem cos_int_0_mathlib (k : ℕ) (Hk : (k : ℝ) ≠ 0) :
    ∫ t in -π..π, cos (k * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun u => cos u) Hk, integral_cos]
  simp only [mul_neg, Real.sin_neg, sin_nPI]
  simp

/-! ## Continuity / integrability of the Dirichlet kernel -/

/-- ORACLE: spectral-theory/DirichletIntegral.v : INR_S_neq_0. -/
theorem INR_S_neq_0 (N : ℕ) : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity

/-- ORACLE: spectral-theory/DirichletIntegral.v : Rcossum_cont. -/
theorem Rcossum_cont (N : ℕ) (x : ℝ) :
    ContinuousAt (fun t => Rsum (fun k => cos (k * t)) N) x := by
  induction N with
  | zero => simp only [Rsum]; exact continuousAt_const
  | succ N ih =>
    simp only [Rsum]
    exact ih.add (cos_lam_cont _).continuousAt

/-- ORACLE: spectral-theory/DirichletIntegral.v : Dsum_cont. -/
theorem Dsum_cont (N : ℕ) (x : ℝ) : ContinuousAt (Dsum N) x := by
  unfold Dsum
  exact continuousAt_const.add (continuousAt_const.mul (Rcossum_cont N x))

theorem Dsum_continuous (N : ℕ) : Continuous (Dsum N) :=
  continuous_iff_continuousAt.2 (Dsum_cont N)

/-- ORACLE: spectral-theory/DirichletIntegral.v : Dsum_RI.
The kernel is Riemann integrable on `[−π, π]` (witness from continuity). -/
noncomputable def Dsum_RI (N : ℕ) : Riemann_integrable (Dsum N) (-π) π :=
  riemann_integrable_of_continuousOn (by linarith [pi_pos]) (Dsum_continuous N).continuousOn

/-- ORACLE: spectral-theory/DirichletIntegral.v : cos_RI. -/
noncomputable def cos_RI (k : ℕ) : Riemann_integrable (fun t => cos (k * t)) (-π) π :=
  riemann_integrable_of_continuousOn (by linarith [pi_pos]) (cos_lam_cont k).continuousOn

/-- `∫_{−π}^{π} Dsum N = 2π` as a mathlib interval integral. -/
theorem dirichlet_integral_mathlib (N : ℕ) : ∫ t in -π..π, Dsum N t = 2 * π := by
  induction N with
  | zero =>
    simp only [Dsum, Rsum, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  | succ N ih =>
    have e : (fun t => Dsum (N + 1) t)
        = fun t => Dsum N t + 2 * cos (((N + 1 : ℕ) : ℝ) * t) := by
      funext t; exact Dsum_S N t
    rw [e, intervalIntegral.integral_add ((Dsum_continuous N).intervalIntegrable _ _)
      (((cos_lam_cont _).const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_mul _ (INR_S_neq_0 N), ih]
    ring

/-- ORACLE: spectral-theory/DirichletIntegral.v : dirichlet_integral.
`∫_{−π}^{π} D_N = 2π`. -/
theorem dirichlet_integral (N : ℕ) : RiemannInt (Dsum_RI N) = 2 * π := by
  rw [RiemannInt_eq, dirichlet_integral_mathlib]

/-- The normalisation: `(1/2π) ∫_{−π}^{π} D_N = 1`. -/
theorem dirichlet_integral_normalised (N : ℕ) :
    (2 * π)⁻¹ * ∫ t in -π..π, Dsum N t = 1 := by
  rw [dirichlet_integral_mathlib]
  exact inv_mul_cancel₀ (by positivity)

/-- The complex kernel `DK N t = Σ_{k=−N}^{N} e^{ikt}` (= `Σ fourier k t`,
`DirichletKernel.DK_eq_fourier`) integrates to `2π` over `[−π, π]`. -/
theorem DK_integral (N : ℕ) :
    ∫ t in -π..π, DirichletKernel.DK N t = 2 * π := by
  simp_rw [DirichletKernel.DK_eq_Dsum]
  rw [intervalIntegral.integral_ofReal, dirichlet_integral_mathlib]
  push_cast; ring

end TDLean.Spectral.DirichletIntegral
