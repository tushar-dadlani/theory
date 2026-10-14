/-
  TDLean.Spectral.GaussPeriodCoeff

  ORACLE: spectral-theory/GaussPeriodCoeff.v

  WHAT IS PROVED. For the scaled Gaussian cosine integrand
  `sg t ξ u = e^{−π t u²} cos (2π u ξ)`: it is continuous (`cont_sg`), integrable on every
  interval (`sg_int`), and the unit-cell substitution
  `unit_shift : ∫_n^{n+1} sg t m u du = ∫_0^1 e^{−π t (x+n)²} cos (2π x m) dx` for `m, n ∈ ℕ`.
  All 3 results ported.

  MATHLIB IDENTIFICATIONS. `continuity` is `Continuous` (`CoqReals.continuity_iff`).
  Rocq's `sg_int` builds a `Riemann_integrable` witness for every `a b`; the mathlib
  counterpart is `IntervalIntegrable` (the repository's bridge goes Riemann ⇒ interval
  integrable, `RiemannInt.Riemann_integrable.intervalIntegrable`; there is no constructor of
  Rocq witnesses from continuity in Lean, and none is needed since `RiemannInt pr` equals
  `∫ x in a..b` for every witness). `unit_shift` is `intervalIntegral.integral_comp_add_right`
  plus `Real.cos_add_int_mul_two_pi`; `unit_shift_coq` keeps Rocq's witnesses.

  FINDINGS. True and correctly stated. The restriction `m, n ∈ ℕ` is only what Rocq's `INR`
  allows: `unit_shift_int` proves it for `m, n ∈ ℤ` (all that is used is `nm ∈ ℤ`).
  Axioms: L1.
-/
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.RiemannInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TDLean.Spectral.GaussPeriodCoeff

open Real MeasureTheory

/-- ORACLE (definition): spectral-theory/GaussPeriodCoeff.v : sg.
`sg t ξ u = e^{−π t u²} cos (2π u ξ)`. -/
noncomputable def sg (t xi u : ℝ) : ℝ := Real.exp (-(π * t * u ^ 2)) * Real.cos (2 * π * u * xi)

/-- ORACLE: spectral-theory/GaussPeriodCoeff.v : cont_sg. -/
theorem cont_sg (t xi : ℝ) : Continuous (sg t xi) := by unfold sg; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodCoeff.v : sg_int.
(Rocq builds a `Riemann_integrable` witness; here mathlib's `IntervalIntegrable`.) -/
theorem sg_int (t xi a b : ℝ) : IntervalIntegrable (sg t xi) volume a b :=
  (cont_sg t xi).intervalIntegrable a b

/-- `unit_shift` for integer `m, n`. -/
theorem unit_shift_int (t : ℝ) (m n : ℤ) :
    ∫ u in (n : ℝ)..(n : ℝ) + 1, sg t m u =
      ∫ x in (0 : ℝ)..1, Real.exp (-(π * t * (x + n) ^ 2)) * Real.cos (2 * π * x * m) := by
  have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (sg t m) (n : ℝ)
  rw [zero_add, add_comm (1 : ℝ)] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sg]
  congr 1
  rw [show 2 * π * (x + n) * m = 2 * π * x * m + ((n * m : ℤ) : ℝ) * (2 * π) by
    push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _

/-- ORACLE: spectral-theory/GaussPeriodCoeff.v : unit_shift.
`∫_n^{n+1} e^{−πtu²} cos (2πum) du = ∫_0^1 e^{−πt(x+n)²} cos (2πxm) dx`, `m, n ∈ ℕ`. -/
theorem unit_shift (t : ℝ) (m n : ℕ) :
    ∫ u in (n : ℝ)..(n : ℝ) + 1, sg t m u =
      ∫ x in (0 : ℝ)..1, Real.exp (-(π * t * (x + n) ^ 2)) * Real.cos (2 * π * x * m) := by
  exact_mod_cast unit_shift_int t m n

/-- `unit_shift` for every pair of Rocq integrability witnesses, as in Rocq. -/
theorem unit_shift_coq (t : ℝ) (m n : ℕ)
    (pr1 : RiemannInt.Riemann_integrable (sg t m) n (n + 1))
    (pr2 : RiemannInt.Riemann_integrable
      (fun x => Real.exp (-(π * t * (x + n) ^ 2)) * Real.cos (2 * π * x * m)) 0 1) :
    RiemannInt.RiemannInt pr1 = RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact unit_shift t m n

end TDLean.Spectral.GaussPeriodCoeff
