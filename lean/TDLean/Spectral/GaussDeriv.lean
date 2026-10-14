/-
  TDLean.Spectral.GaussDeriv

  ORACLE: spectral-theory/GaussDeriv.v

  WHAT IS PROVED. The elementary antiderivative behind the Gaussian "Leibniz gap" plan:
  * `dexp_pi`: `d/dx e^{−πx²} = −2πx·e^{−πx²}`;
  * `cont_deriv_integrand`: `x ↦ 2πx·e^{−πx²}` is continuous;
  * `gauss_deriv_ftc`: `∫_A^B 2πx·e^{−πx²} dx = e^{−πA²} − e^{−πB²}` (`A ≤ B`), by the FTC on
    the antiderivative `−exp_pi`.
  All 3 Rocq results are ported.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`),
  `continuity` is `Continuous`, `RiemannInt pr` is `∫ x in A..B` for every witness
  (`RiemannInt.RiemannInt_eq`); the witness is kept in `gauss_deriv_ftc`. `exp_pi` is
  `GaussPiValue.exp_pi`.

  MATHLIB IDENTIFICATIONS. `gauss_deriv_ftc` is `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  (through `ContinuousCoV.FTC_antideriv`). Beyond Rocq, the tail the Rocq header announces
  ("letting `B → ∞`") is proved as a Lebesgue integral:
  `∫_{(A,∞)} 2πx·e^{−πx²} dx = e^{−πA²}` (`integral_Ioi_deriv_integrand`, by
  `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`).

  FINDINGS. All true as stated. `A ≤ B` is unnecessary (`gauss_deriv_integral`, all `A, B`).
  Rocq "no new axioms (classical Reals only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.GaussPiValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace TDLean.Spectral.GaussDeriv

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue

/-- ORACLE: spectral-theory/GaussDeriv.v : dexp_pi. `d/dx e^{−πx²} = −2πx·e^{−πx²}`. -/
theorem dexp_pi (x : ℝ) : HasDerivAt exp_pi (-(2 * π * x) * exp_pi x) x := by
  have h1 : HasDerivAt (fun z : ℝ => -(π * z ^ 2)) (-(2 * π * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul π).neg
    convert this using 1; push_cast; ring
  have h := h1.exp
  unfold exp_pi
  convert h using 1; ring

/-- `dexp_pi` with Rocq's `derivable_pt_lim`. -/
theorem dexp_pi_coq (x : ℝ) : CoqReals.derivable_pt_lim exp_pi x (-(2 * π * x) * exp_pi x) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2 (dexp_pi x)

/-- ORACLE: spectral-theory/GaussDeriv.v : cont_deriv_integrand. -/
theorem cont_deriv_integrand : Continuous fun x => 2 * π * x * exp_pi x := by
  unfold exp_pi; fun_prop

/-- `−exp_pi` is an antiderivative of `2πx·e^{−πx²}`. -/
theorem hasDerivAt_neg_exp_pi (x : ℝ) :
    HasDerivAt (fun y => -exp_pi y) (2 * π * x * exp_pi x) x := by
  convert (dexp_pi x).neg using 1; ring

/-- `∫_A^B 2πx·e^{−πx²} dx = e^{−πA²} − e^{−πB²}` for all `A, B`. -/
theorem gauss_deriv_integral (A B : ℝ) :
    ∫ x in A..B, 2 * π * x * exp_pi x = exp_pi A - exp_pi B := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_neg_exp_pi x)
    (cont_deriv_integrand.intervalIntegrable A B)]
  ring

/-- ORACLE: spectral-theory/GaussDeriv.v : gauss_deriv_ftc. The exact tail
`∫_A^B 2πx·e^{−πx²} = e^{−πA²} − e^{−πB²}`, for every witness (`A ≤ B` is not needed:
`gauss_deriv_integral`). -/
theorem gauss_deriv_ftc (A B : ℝ)
    (pr : RiemannInt.Riemann_integrable (fun x => 2 * π * x * exp_pi x) A B) (hAB : A ≤ B) :
    RiemannInt.RiemannInt pr = exp_pi A - exp_pi B := by
  rw [RiemannInt.RiemannInt_eq,
    ContinuousCoV.FTC_antideriv _ (fun y => -exp_pi y) A B hAB
      (fun x _ _ => cont_deriv_integrand.continuousAt) (fun x _ => hasDerivAt_neg_exp_pi x)]
  ring

/-- `e^{−πx²} → 0` as `x → ∞`. -/
theorem tendsto_exp_pi_atTop : Tendsto exp_pi atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(π * x ^ 2)) atTop atBot := by
    refine tendsto_neg_atTop_atBot.comp ?_
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop pi_pos
  exact Real.tendsto_exp_atBot.comp h

/-- Beyond Rocq: the `B → ∞` tail as a Lebesgue integral,
`∫_{(A,∞)} 2πx·e^{−πx²} dx = e^{−πA²}`. -/
theorem integral_Ioi_deriv_integrand (A : ℝ) :
    ∫ x in Set.Ioi A, 2 * π * x * exp_pi x = exp_pi A := by
  have hint : Integrable fun x => 2 * π * x * exp_pi x := by
    have := (integrable_mul_exp_neg_mul_sq pi_pos).const_mul (2 * π)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [exp_pi, neg_mul]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun y => -exp_pi y) (m := 0)
    (hasDerivAt_neg_exp_pi A).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_neg_exp_pi x) hint.integrableOn
    (by simpa using tendsto_exp_pi_atTop.neg)
  rw [h]; ring

end TDLean.Spectral.GaussDeriv
