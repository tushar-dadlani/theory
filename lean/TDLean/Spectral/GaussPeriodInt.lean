/-
  TDLean.Spectral.GaussPeriodInt

  ORACLE: spectral-theory/GaussPeriodInt.v

  WHAT THE ROCQ FILE PROVES. The finite period integral of the Poisson→θ line: for `t ∈ ℝ`,
  `m, M ∈ ℕ`,
  `∫_{−(M+1)}^{M+1} e^{−πtu²} cos(2πum) du = ∫_0^1 gTheta_partial t x M · cos(2πxm) dx`
  (`period_integral`), where `gTheta_partial t x M = Σ_{n≤M} e^{−π(x+n)²t} +
  Σ_{n≤M} e^{−π(x−(n+1))²t}` (GaussPeriodization). Steps: the cell integrands `Rc`, `Lc`
  (shifted Gaussians times `cos(2πxm)`) are continuous (`cont_Rc`, `cont_Lc`) and integrable
  on every interval (`Rc_int`, `Lc_int`); each half `∫_0^{M+1}`, `∫_{−(M+1)}^0` is `∫_0^1` of
  a partial sum of cells (`right_reduction`, `left_reduction`); the sums of cells are
  `cos(2πxm) · gRp`, `cos(2πxm) · gLp` (`sum_Rc_eq`, `sum_Lc_eq`). All 9 results ported (and
  the definitions `Rc`, `Lc`).

  MATHLIB IDENTIFICATIONS. Rocq's `RiemannInt pr` is `∫ x in a..b` for every witness; the
  Rocq-witness statements keep the witnesses (`right_reduction`, `left_reduction`,
  `period_integral`), with mathlib forms `*_integral` (no witnesses, no hypotheses). Rocq's
  witness-building lemmas `Rc_int`, `Lc_int` become `IntervalIntegrable`. `sum_f_R0 f M` is
  `∑ n ∈ range (M+1), f n` (`CoqReals`). Chasles is
  `intervalIntegral.sum_integral_adjacent_intervals` (GaussChasles), the unit shifts are
  `intervalIntegral.integral_comp_add_right` (GaussPeriodCoeff/GaussPeriodSum).

  FINDINGS. True as stated, for every real `t` (no positivity of `t` is used: the ranges are
  finite). Nothing here is a limit: `M` is fixed; the `M → ∞` step and the Fourier
  coefficient are in other files. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodization
import TDLean.Spectral.GaussPeriodCoeff
import TDLean.Spectral.GaussPeriodSum
import TDLean.Spectral.GaussChasles

namespace TDLean.Spectral.GaussPeriodInt

open Real MeasureTheory Finset TDLean.Spectral.GaussPeriodization
  TDLean.Spectral.GaussPeriodCoeff TDLean.Spectral.GaussPeriodSum TDLean.Spectral.GaussChasles

/-- ORACLE (definition): spectral-theory/GaussPeriodInt.v : Rc.
    The right cell integrand `e^{−πt(x+n)²} cos(2πxm)`. -/
noncomputable def Rc (t : ℝ) (m n : ℕ) : ℝ → ℝ :=
  fun x => Real.exp (-(π * t * (x + n) ^ 2)) * Real.cos (2 * π * x * m)

/-- ORACLE (definition): spectral-theory/GaussPeriodInt.v : Lc.
    The left cell integrand `e^{−πt(x−(n+1))²} cos(2πxm)`. -/
noncomputable def Lc (t : ℝ) (m n : ℕ) : ℝ → ℝ :=
  fun x => Real.exp (-(π * t * (x - ((n + 1 : ℕ) : ℝ)) ^ 2)) * Real.cos (2 * π * x * m)

/-- ORACLE: spectral-theory/GaussPeriodInt.v : cont_Rc. -/
theorem cont_Rc (t : ℝ) (m n : ℕ) : Continuous (Rc t m n) := by unfold Rc; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodInt.v : cont_Lc. -/
theorem cont_Lc (t : ℝ) (m n : ℕ) : Continuous (Lc t m n) := by unfold Lc; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodInt.v : Rc_int.
    (Rocq builds a `Riemann_integrable` witness; here mathlib's `IntervalIntegrable`.) -/
theorem Rc_int (t : ℝ) (m n : ℕ) (a b : ℝ) : IntervalIntegrable (Rc t m n) volume a b :=
  (cont_Rc t m n).intervalIntegrable a b

/-- ORACLE: spectral-theory/GaussPeriodInt.v : Lc_int. (As `Rc_int`.) -/
theorem Lc_int (t : ℝ) (m n : ℕ) (a b : ℝ) : IntervalIntegrable (Lc t m n) volume a b :=
  (cont_Lc t m n).intervalIntegrable a b

/-! ## The two halves -/

/-- `right_reduction` over mathlib's integral. -/
theorem right_reduction_integral (t : ℝ) (m M : ℕ) :
    ∫ u in (0 : ℝ)..((M + 1 : ℕ) : ℝ), sg t m u
      = ∫ x in (0 : ℝ)..1, ∑ n ∈ range (M + 1), Rc t m n x := by
  rw [chasles_R_integral, RInt_sum _ 0 1 (cont_Rc t m) zero_le_one M]
  exact Finset.sum_congr rfl fun n _ => unit_shift t m n

/-- ORACLE: spectral-theory/GaussPeriodInt.v : right_reduction.
    `∫_0^{M+1} sg = ∫_0^1 Σ_{n≤M} Rc n`, for every pair of Rocq witnesses. -/
theorem right_reduction (t : ℝ) (m M : ℕ)
    (pr : RiemannInt.Riemann_integrable (sg t m) 0 ((M + 1 : ℕ) : ℝ))
    (prS : RiemannInt.Riemann_integrable (fun x => ∑ n ∈ range (M + 1), Rc t m n x) 0 1) :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt prS := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact right_reduction_integral t m M

/-- `left_reduction` over mathlib's integral. -/
theorem left_reduction_integral (t : ℝ) (m M : ℕ) :
    ∫ u in (-((M + 1 : ℕ) : ℝ))..0, sg t m u
      = ∫ x in (0 : ℝ)..1, ∑ n ∈ range (M + 1), Lc t m n x := by
  rw [chasles_L_integral, RInt_sum_all _ 0 1 M fun n => Lc_int t m n 0 1]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := unit_shift_neg t m (n + 1)
  rw [show -(((n + 1 : ℕ) : ℝ)) + 1 = -(n : ℝ) by push_cast; ring] at h
  exact h

/-- ORACLE: spectral-theory/GaussPeriodInt.v : left_reduction.
    `∫_{−(M+1)}^0 sg = ∫_0^1 Σ_{n≤M} Lc n`, for every pair of Rocq witnesses. -/
theorem left_reduction (t : ℝ) (m M : ℕ)
    (pr : RiemannInt.Riemann_integrable (sg t m) (-((M + 1 : ℕ) : ℝ)) 0)
    (prS : RiemannInt.Riemann_integrable (fun x => ∑ n ∈ range (M + 1), Lc t m n x) 0 1) :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt prS := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact left_reduction_integral t m M

/-! ## The sums of cells are the partial periodisations -/

/-- ORACLE: spectral-theory/GaussPeriodInt.v : sum_Rc_eq. -/
theorem sum_Rc_eq (t : ℝ) (m M : ℕ) (x : ℝ) :
    ∑ n ∈ range (M + 1), Rc t m n x = Real.cos (2 * π * x * m) * gRp t x M := by
  rw [gRp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Rc, gR]
  rw [mul_comm, show π * t * (x + n) ^ 2 = π * (x + n) ^ 2 * t by ring]

/-- ORACLE: spectral-theory/GaussPeriodInt.v : sum_Lc_eq. -/
theorem sum_Lc_eq (t : ℝ) (m M : ℕ) (x : ℝ) :
    ∑ n ∈ range (M + 1), Lc t m n x = Real.cos (2 * π * x * m) * gLp t x M := by
  rw [gLp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Lc, gL]
  rw [mul_comm]
  push_cast
  ring_nf

/-! ## The combine -/

/-- `period_integral` over mathlib's integral:
    `∫_{−(M+1)}^{M+1} e^{−πtu²} cos(2πum) du = ∫_0^1 gTheta_partial t x M · cos(2πxm) dx`. -/
theorem period_integral_integral (t : ℝ) (m M : ℕ) :
    ∫ u in (-((M + 1 : ℕ) : ℝ))..((M + 1 : ℕ) : ℝ), sg t m u
      = ∫ x in (0 : ℝ)..1, gTheta_partial t x M * Real.cos (2 * π * x * m) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (sg_int t m _ _)
    (sg_int t m _ _), left_reduction_integral, right_reduction_integral,
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [sum_Rc_eq, sum_Lc_eq, gTheta_partial]
    ring
  · exact (continuous_finset_sum _ fun n _ => cont_Lc t m n).intervalIntegrable _ _
  · exact (continuous_finset_sum _ fun n _ => cont_Rc t m n).intervalIntegrable _ _

/-- ORACLE: spectral-theory/GaussPeriodInt.v : period_integral.
    For every pair of Rocq witnesses. -/
theorem period_integral (t : ℝ) (m M : ℕ)
    (pr : RiemannInt.Riemann_integrable (sg t m) (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ))
    (prT : RiemannInt.Riemann_integrable
      (fun x => gTheta_partial t x M * Real.cos (2 * π * x * m)) 0 1) :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt prT := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact period_integral_integral t m M

end TDLean.Spectral.GaussPeriodInt
