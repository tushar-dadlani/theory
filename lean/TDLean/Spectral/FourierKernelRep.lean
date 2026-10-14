/-
  TDLean.Spectral.FourierKernelRep

  ORACLE: spectral-theory/FourierKernelRep.v

  WHAT IS PROVED. All 19 Rocq results and the 9 definitions. For a continuous `f : ℝ → ℝ`,
  the Fourier partial sum is the Dirichlet-kernel convolution (`kernel_representation`):
    `S_N f(x) = a₀/2 + Σ_{k=1}^{N} (a_k cos kx + b_k sin kx) = (1/2π) ∫_{−π}^{π} f(y) D_N(x−y) dy`,
  with `a_k = (1/π)∫ f(y) cos ky dy`, `b_k = (1/π)∫ f(y) sin ky dy` and
  `D_N t = Dsum N t = 1 + 2 Σ_{k=1}^{N} cos kt`. Route as in Rocq: the single-mode identity
  `∫ f(y) cos(k(x−y)) dy = cos kx ∫ f cos ky + sin kx ∫ f sin ky` (`single_mode`), then induction
  on `N` through `Dsum_S` (`conv_base`, `conv_step`, `J_eq`, `KN_eq_SN`). The continuity lemmas
  (`cont_*`), the integrability witnesses (`RIc`, `ri_*`) and the `Rsum` algebra
  (`Rsum_scal`, `Rsum_ext`) are ported one by one.

  TRANSCRIPTION. Rocq's `Section` variable `f` and hypothesis `Cf : continuity f` become
  explicit arguments `f`, `Cf : Continuous f`. `Riemann_integrable`, `RiemannInt` are
  `RiemannInt.Riemann_integrable`, `RiemannInt.RiemannInt` (a witness-independent value,
  `RiemannInt_eq : RiemannInt pr = ∫ x in a..b, f x`); Rocq's `RIc` (a `Lemma` returning the
  witness, stdlib `continuity_implies_RiemannInt`) is the `def`
  `RiemannSumGeneral.riemann_integrable_of_continuousOn`. `Rsum` is `DirichletKernel.Rsum`
  (`Rsum h N = Σ_{k=1}^{N} h k`), `Dsum` is `DirichletKernel.Dsum`, `INR k` is `(k : ℝ)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `acoef_eq`, `bcoef_eq`, `KN_eq`: the coefficients and
  the kernel side as mathlib interval integrals; `kernel_representation_integral`: the theorem
  with `∫ y in -π..π` and no witnesses; `kernel_representation_DK`: the same with the complex
  kernel `DK N t = Σ_{k=−N}^{N} e^{ikt}` (`DirichletKernel.DK_eq_Dsum`).

  FINDINGS. All true as stated, none vacuous (the witnesses exist for every continuous `f`).
  Several continuity lemmas do not use `Cf` (`cont_sub`, `cont_coskxy`, `cont_Dshift`). The
  header's F3 (pointwise convergence `S_N f(x) → f(x)`) is not in this file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierPartialSum

namespace TDLean.Spectral.FourierKernelRep

open Real
open TDLean.Spectral.FourierRL (cos_lam_cont sin_lam_cont)
open TDLean.Spectral.DirichletKernel (Rsum Dsum Dsum_S)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)
open TDLean.Spectral.DirichletIntegral (Dsum_continuous)

/-! ## Continuity of the integrands -/

/-- ORACLE: spectral-theory/FourierKernelRep.v : RIc.
A continuous function is Riemann integrable on `[−π, π]` (the witness). -/
noncomputable def RIc (g : ℝ → ℝ) (Cg : Continuous g) : Riemann_integrable g (-π) π :=
  riemann_integrable_of_continuousOn (by linarith [pi_pos]) Cg.continuousOn

section KernelRep

variable (f : ℝ → ℝ) (Cf : Continuous f)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_fcos. -/
theorem cont_fcos (k : ℕ) : Continuous fun y => f y * cos (k * y) := Cf.mul (cos_lam_cont _)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_fsin. -/
theorem cont_fsin (k : ℕ) : Continuous fun y => f y * sin (k * y) := Cf.mul (sin_lam_cont _)

/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_sub. -/
theorem cont_sub (x : ℝ) : Continuous fun y : ℝ => x - y := continuous_const.sub continuous_id

/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_coskxy. -/
theorem cont_coskxy (k : ℕ) (x : ℝ) : Continuous fun y : ℝ => cos (k * (x - y)) := by
  fun_prop

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_fDcos. -/
theorem cont_fDcos (k : ℕ) (x : ℝ) : Continuous fun y => f y * cos (k * (x - y)) :=
  Cf.mul (cont_coskxy k x)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_u. -/
theorem cont_u (k : ℕ) (x : ℝ) :
    Continuous fun y => cos (k * x) * (f y * cos (k * y)) :=
  continuous_const.mul (cont_fcos f Cf k)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_v. -/
theorem cont_v (k : ℕ) (x : ℝ) :
    Continuous fun y => sin (k * x) * (f y * sin (k * y)) :=
  continuous_const.mul (cont_fsin f Cf k)

/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_Dshift. -/
theorem cont_Dshift (N : ℕ) (x : ℝ) : Continuous fun y => Dsum N (x - y) :=
  (Dsum_continuous N).comp (cont_sub x)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_fD. -/
theorem cont_fD (N : ℕ) (x : ℝ) : Continuous fun y => f y * Dsum N (x - y) :=
  Cf.mul (cont_Dshift N x)

include Cf in
/-- ORACLE: spectral-theory/FourierKernelRep.v : cont_scal2. -/
theorem cont_scal2 (k : ℕ) (x : ℝ) : Continuous fun y => 2 * (f y * cos (k * (x - y))) :=
  continuous_const.mul (cont_fDcos f Cf k x)

/-! ## Witnesses and the Fourier data -/

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : ri_fcos. -/
noncomputable def ri_fcos (k : ℕ) : Riemann_integrable (fun y => f y * cos (k * y)) (-π) π :=
  RIc _ (cont_fcos f Cf k)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : ri_fsin. -/
noncomputable def ri_fsin (k : ℕ) : Riemann_integrable (fun y => f y * sin (k * y)) (-π) π :=
  RIc _ (cont_fsin f Cf k)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : ri_fDcos. -/
noncomputable def ri_fDcos (k : ℕ) (x : ℝ) :
    Riemann_integrable (fun y => f y * cos (k * (x - y))) (-π) π :=
  RIc _ (cont_fDcos f Cf k x)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : ri_fD. -/
noncomputable def ri_fD (N : ℕ) (x : ℝ) :
    Riemann_integrable (fun y => f y * Dsum N (x - y)) (-π) π :=
  RIc _ (cont_fD f Cf N x)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : acoef.
`a_k = (1/π) ∫_{−π}^{π} f(y) cos(ky) dy`. -/
noncomputable def acoef (k : ℕ) : ℝ := π⁻¹ * RiemannInt (ri_fcos f Cf k)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : bcoef.
`b_k = (1/π) ∫_{−π}^{π} f(y) sin(ky) dy`. -/
noncomputable def bcoef (k : ℕ) : ℝ := π⁻¹ * RiemannInt (ri_fsin f Cf k)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : SN.
The Fourier partial sum `a₀/2 + Σ_{k=1}^{N} (a_k cos kx + b_k sin kx)`. -/
noncomputable def SN (N : ℕ) (x : ℝ) : ℝ :=
  acoef f Cf 0 / 2 + Rsum (fun k => acoef f Cf k * cos (k * x) + bcoef f Cf k * sin (k * x)) N

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : KN.
The kernel side `(1/2π) ∫_{−π}^{π} f(y) D_N(x − y) dy`. -/
noncomputable def KN (N : ℕ) (x : ℝ) : ℝ := (2 * π)⁻¹ * RiemannInt (ri_fD f Cf N x)

/-- ORACLE (definition): spectral-theory/FourierKernelRep.v : term.
`cos kx ∫ f cos ky + sin kx ∫ f sin ky`. -/
noncomputable def term (x : ℝ) (k : ℕ) : ℝ :=
  cos (k * x) * RiemannInt (ri_fcos f Cf k) + sin (k * x) * RiemannInt (ri_fsin f Cf k)

/-! ## `Rsum` algebra -/

/-- ORACLE: spectral-theory/FourierKernelRep.v : Rsum_scal. -/
theorem Rsum_scal (c : ℝ) (h : ℕ → ℝ) (N : ℕ) : Rsum (fun k => c * h k) N = c * Rsum h N := by
  induction N with
  | zero => simp [Rsum]
  | succ N ih => simp only [Rsum, ih]; ring

/-- ORACLE: spectral-theory/FourierKernelRep.v : Rsum_ext. -/
theorem Rsum_ext (g h : ℕ → ℝ) (N : ℕ) (H : ∀ k, g k = h k) : Rsum g N = Rsum h N := by
  rw [show g = h from funext H]

/-! ## The single-mode identity and the assembly -/

/-- ORACLE: spectral-theory/FourierKernelRep.v : single_mode.
`∫ f(y) cos(k(x − y)) dy = cos kx ∫ f cos ky + sin kx ∫ f sin ky`. -/
theorem single_mode (k : ℕ) (x : ℝ) : RiemannInt (ri_fDcos f Cf k x) = term f Cf x k := by
  rw [term, RiemannInt_eq, RiemannInt_eq, RiemannInt_eq]
  have e : (fun y => f y * cos (k * (x - y)))
      = fun y => cos (k * x) * (f y * cos (k * y)) + sin (k * x) * (f y * sin (k * y)) := by
    funext y; rw [mul_sub, cos_sub]; ring
  rw [e, intervalIntegral.integral_add ((cont_u f Cf k x).intervalIntegrable _ _)
    ((cont_v f Cf k x).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/FourierKernelRep.v : conv_base. `D_0 ≡ 1`. -/
theorem conv_base (x : ℝ) : RiemannInt (ri_fD f Cf 0 x) = RiemannInt (ri_fcos f Cf 0) := by
  rw [RiemannInt_eq, RiemannInt_eq]
  congr 1; funext y; simp [Dsum, Rsum]

/-- ORACLE: spectral-theory/FourierKernelRep.v : conv_step. Peel the top mode via `Dsum_S`. -/
theorem conv_step (N : ℕ) (x : ℝ) :
    RiemannInt (ri_fD f Cf (N + 1) x)
      = RiemannInt (ri_fD f Cf N x) + 2 * RiemannInt (ri_fDcos f Cf (N + 1) x) := by
  rw [RiemannInt_eq, RiemannInt_eq, RiemannInt_eq]
  have e : (fun y => f y * Dsum (N + 1) (x - y))
      = fun y => f y * Dsum N (x - y) + 2 * (f y * cos (((N + 1 : ℕ) : ℝ) * (x - y))) := by
    funext y; rw [Dsum_S]; ring
  rw [e, intervalIntegral.integral_add ((cont_fD f Cf N x).intervalIntegrable _ _)
    ((cont_scal2 f Cf (N + 1) x).intervalIntegrable _ _), intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/FourierKernelRep.v : J_eq.
`∫ f(y) D_N(x − y) dy = ∫ f + 2 Σ_{k=1}^{N} term x k`. -/
theorem J_eq (N : ℕ) (x : ℝ) :
    RiemannInt (ri_fD f Cf N x) = RiemannInt (ri_fcos f Cf 0) + 2 * Rsum (term f Cf x) N := by
  induction N with
  | zero => rw [conv_base]; simp [Rsum]
  | succ N ih => rw [conv_step, ih, single_mode]; simp only [Rsum]; ring

/-- ORACLE: spectral-theory/FourierKernelRep.v : KN_eq_SN. -/
theorem KN_eq_SN (N : ℕ) (x : ℝ) : KN f Cf N x = SN f Cf N x := by
  have hpi : π ≠ 0 := pi_pos.ne'
  have hterm : Rsum (term f Cf x) N
      = π * Rsum (fun k => acoef f Cf k * cos (k * x) + bcoef f Cf k * sin (k * x)) N := by
    rw [← Rsum_scal]
    refine Rsum_ext _ _ _ fun k => ?_
    simp only [term, acoef, bcoef]; field_simp
  rw [KN, SN, J_eq, hterm, acoef]
  generalize Rsum (fun k => acoef f Cf k * cos (k * x) + bcoef f Cf k * sin (k * x)) N = R
  field_simp

/-- ORACLE: spectral-theory/FourierKernelRep.v : kernel_representation.
**`S_N f(x) = (1/2π) ∫_{−π}^{π} f(y) D_N(x − y) dy`** for continuous `f`. -/
theorem kernel_representation (N : ℕ) (x : ℝ) : SN f Cf N x = KN f Cf N x :=
  (KN_eq_SN f Cf N x).symm

/-! ## Mathlib integrals (beyond Rocq) -/

/-- `a_k = π⁻¹ ∫_{−π}^{π} f(y) cos(ky) dy`. -/
theorem acoef_eq (k : ℕ) : acoef f Cf k = π⁻¹ * ∫ y in -π..π, f y * cos (k * y) := by
  rw [acoef, RiemannInt_eq]

/-- `b_k = π⁻¹ ∫_{−π}^{π} f(y) sin(ky) dy`. -/
theorem bcoef_eq (k : ℕ) : bcoef f Cf k = π⁻¹ * ∫ y in -π..π, f y * sin (k * y) := by
  rw [bcoef, RiemannInt_eq]

/-- The kernel side as a mathlib interval integral. -/
theorem KN_eq (N : ℕ) (x : ℝ) :
    KN f Cf N x = (2 * π)⁻¹ * ∫ y in -π..π, f y * Dsum N (x - y) := by
  rw [KN, RiemannInt_eq]

include Cf in
/-- **The kernel representation over mathlib's integral**:
`a₀/2 + Σ_{k=1}^{N} (a_k cos kx + b_k sin kx) = (2π)⁻¹ ∫_{−π}^{π} f(y) D_N(x − y) dy`. -/
theorem kernel_representation_integral (N : ℕ) (x : ℝ) :
    (π⁻¹ * ∫ y in -π..π, f y) / 2 + ∑ k ∈ Finset.Icc 1 N,
        ((π⁻¹ * ∫ y in -π..π, f y * cos (k * y)) * cos (k * x)
          + (π⁻¹ * ∫ y in -π..π, f y * sin (k * y)) * sin (k * x))
      = (2 * π)⁻¹ * ∫ y in -π..π, f y * Dsum N (x - y) := by
  rw [← KN_eq f Cf, ← kernel_representation, SN, DirichletKernel.Rsum_eq]
  simp only [acoef_eq f Cf, bcoef_eq f Cf, Nat.cast_zero, zero_mul, cos_zero, mul_one]

/-- The same with the complex kernel `DK N t = Σ_{k=−N}^{N} e^{ikt}`. -/
theorem kernel_representation_DK (N : ℕ) (x : ℝ) :
    (SN f Cf N x : ℂ)
      = ((2 * π)⁻¹ : ℂ) * ∫ y in -π..π, (f y : ℂ) * DirichletKernel.DK N (x - y) := by
  simp_rw [DirichletKernel.DK_eq_Dsum, ← Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal, kernel_representation, KN_eq]
  push_cast; rfl

end KernelRep

end TDLean.Spectral.FourierKernelRep
