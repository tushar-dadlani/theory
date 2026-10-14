/-
  TDLean.Spectral.GaussPeriodSum

  ORACLE: spectral-theory/GaussPeriodSum.v

  WHAT IS PROVED. Two atoms of the finite-sum assembly of `∫_{−N}^{N}` of the scaled
  Gaussian cosine `sg t ξ u = e^{−πtu²} cos (2πuξ)` (`GaussPeriodCoeff.sg`):
  * `unit_shift_neg`: the left-cell substitution
    `∫_{−n}^{−n+1} sg t m u du = ∫_0^1 e^{−πt(x−n)²} cos (2πxm) dx` (`m, n ∈ ℕ`);
  * `cont_sum`: a finite sum `x ↦ ∑_{n ≤ M} h n x` of continuous functions is continuous;
  * `RInt_sum`: `∫_a^b ∑_{n ≤ M} h n = ∑_{n ≤ M} ∫_a^b h n` (continuous `h n`, `a ≤ b`).
  All 3 results ported.

  MATHLIB IDENTIFICATIONS. `sum_f_R0 f M` is `∑ n ∈ range (M + 1), f n`
  (`CoqReals.sum_f_R0_eq`), `continuity` is `Continuous`. `unit_shift_neg` is
  `GaussPeriodCoeff.unit_shift_int` at `−n` (`intervalIntegral.integral_comp_add_right` and
  `Real.cos_add_int_mul_two_pi`); `RInt_sum` is `intervalIntegral.integral_finset_sum`.
  Rocq's `RiemannInt pr` is `∫ x in a..b` for every witness (`RiemannInt.RiemannInt_eq`);
  the `_coq` versions keep Rocq's witnesses.

  FINDINGS. True and correctly stated. Unneeded hypotheses: `RInt_sum` holds for any
  interval-integrable family and any order of `a, b` (`RInt_sum_all`); `unit_shift_neg`
  holds for `m, n ∈ ℤ` (`unit_shift_neg_int`). Axioms: L1.
-/
import TDLean.Spectral.GaussPeriodCoeff
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.RiemannInt

namespace TDLean.Spectral.GaussPeriodSum

open Real MeasureTheory Finset TDLean.Spectral.GaussPeriodCoeff

/-- `unit_shift_neg` for integer `m, n`. -/
theorem unit_shift_neg_int (t : ℝ) (m n : ℤ) :
    ∫ u in -(n : ℝ)..-(n : ℝ) + 1, sg t m u =
      ∫ x in (0 : ℝ)..1, Real.exp (-(π * t * (x - n) ^ 2)) * Real.cos (2 * π * x * m) := by
  have h := unit_shift_int t m (-n)
  push_cast at h
  simpa [sub_eq_add_neg] using h

/-- ORACLE: spectral-theory/GaussPeriodSum.v : unit_shift_neg.
`∫_{−n}^{−n+1} e^{−πtu²} cos (2πum) du = ∫_0^1 e^{−πt(x−n)²} cos (2πxm) dx`, `m, n ∈ ℕ`. -/
theorem unit_shift_neg (t : ℝ) (m n : ℕ) :
    ∫ u in -(n : ℝ)..-(n : ℝ) + 1, sg t m u =
      ∫ x in (0 : ℝ)..1, Real.exp (-(π * t * (x - n) ^ 2)) * Real.cos (2 * π * x * m) := by
  exact_mod_cast unit_shift_neg_int t m n

/-- `unit_shift_neg` for every pair of Rocq integrability witnesses, as in Rocq. -/
theorem unit_shift_neg_coq (t : ℝ) (m n : ℕ)
    (pr1 : RiemannInt.Riemann_integrable (sg t m) (-n) (-n + 1))
    (pr2 : RiemannInt.Riemann_integrable
      (fun x => Real.exp (-(π * t * (x - n) ^ 2)) * Real.cos (2 * π * x * m)) 0 1) :
    RiemannInt.RiemannInt pr1 = RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact unit_shift_neg t m n

/-- ORACLE: spectral-theory/GaussPeriodSum.v : cont_sum.
A finite sum of continuous functions is continuous. -/
theorem cont_sum (h : ℕ → ℝ → ℝ) (M : ℕ) (hc : ∀ n, Continuous (h n)) :
    Continuous fun x => ∑ n ∈ range (M + 1), h n x :=
  continuous_finset_sum _ fun n _ => hc n

/-- `RInt_sum` for any interval-integrable family, no order on `a, b`. -/
theorem RInt_sum_all (h : ℕ → ℝ → ℝ) (a b : ℝ) (M : ℕ)
    (hi : ∀ n, IntervalIntegrable (h n) volume a b) :
    ∫ x in a..b, ∑ n ∈ range (M + 1), h n x = ∑ n ∈ range (M + 1), ∫ x in a..b, h n x :=
  intervalIntegral.integral_finset_sum fun n _ => hi n

/-- ORACLE: spectral-theory/GaussPeriodSum.v : RInt_sum.
`∫_a^b ∑_{n≤M} h n = ∑_{n≤M} ∫_a^b h n` for continuous `h n`. -/
theorem RInt_sum (h : ℕ → ℝ → ℝ) (a b : ℝ) (hc : ∀ n, Continuous (h n)) (_hab : a ≤ b)
    (M : ℕ) :
    ∫ x in a..b, ∑ n ∈ range (M + 1), h n x = ∑ n ∈ range (M + 1), ∫ x in a..b, h n x :=
  RInt_sum_all h a b M fun n => (hc n).intervalIntegrable a b

/-- `RInt_sum` for every family of Rocq witnesses, as in Rocq. -/
theorem RInt_sum_coq (h : ℕ → ℝ → ℝ) (a b : ℝ) (hc : ∀ n, Continuous (h n)) (hab : a ≤ b)
    (M : ℕ) (prS : RiemannInt.Riemann_integrable (fun x => ∑ n ∈ range (M + 1), h n x) a b)
    (prs : ∀ n, RiemannInt.Riemann_integrable (h n) a b) :
    RiemannInt.RiemannInt prS = ∑ n ∈ range (M + 1), RiemannInt.RiemannInt (prs n) := by
  simp only [RiemannInt.RiemannInt_eq]
  exact RInt_sum h a b hc hab M

end TDLean.Spectral.GaussPeriodSum
