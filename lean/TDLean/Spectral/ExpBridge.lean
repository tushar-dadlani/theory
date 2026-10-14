/-
  TDLean.Spectral.ExpBridge

  ORACLE: spectral-theory/ExpBridge.v

  What the Rocq file proves. Four results:
  * `cont_exp`: `exp` is continuous at every point;
  * `exp_mono_le`: `a ≤ b → exp a ≤ exp b`;
  * `Cintf_exp_cov`: for continuous `F : ℝ → ℂ` and `a ≤ b`,
    `∫ₐᵇ F(eᵗ) eᵗ dt = ∫_{eᵃ}^{eᵇ} F(u) du` (the substitution `u = eᵗ`);
  * `cell_cov`: the instance `a = ln (k+1)`, `b = ln (k+2)`:
    `∫_{ln(k+1)}^{ln(k+2)} F(eᵗ) eᵗ dt = ∫_{k+1}^{k+2} F(u) du`.

  mathlib identification. `Cintf` is `∫ x in a..b` (`CIntegral2.Cintf_eq`); `cont_exp` is
  `Real.continuous_exp.continuousAt` (via `CoqReals.continuity_pt_iff`), `exp_mono_le` is
  `Real.exp_le_exp`; `Cintf_exp_cov` is `intervalIntegral.integral_comp_smul_deriv` with
  `f = Real.exp`, `f' = Real.exp`. Coq `ln` is `Real.log` on positive arguments
  (`CoqReals.ln_of_pos`), which is all `cell_cov` uses.

  Findings. Correct as stated. The hypothesis `a ≤ b` of `Cintf_exp_cov` is unnecessary
  (the substitution holds for any `a, b`; `Cintf_exp_cov` is stated without it), and the
  continuity hypothesis on the composite integrand is implied by continuity of `F`.
  No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TDLean.Spectral.ExpBridge

open TDLean.Spectral.CoqReals TDLean.Spectral.CIntegral2

/-- ORACLE: spectral-theory/ExpBridge.v : cont_exp. `exp` is continuous at every point
    (stated with Coq's `continuity_pt`, which is `ContinuousAt`). -/
theorem cont_exp (x : ℝ) : continuity_pt Real.exp x :=
  (continuity_pt_iff _ _).2 Real.continuous_exp.continuousAt

/-- ORACLE: spectral-theory/ExpBridge.v : exp_mono_le. -/
theorem exp_mono_le (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/ExpBridge.v : Cintf_exp_cov.
    For continuous `F : ℝ → ℂ`, `∫ₐᵇ F(eᵗ) eᵗ dt = ∫_{eᵃ}^{eᵇ} F(u) du`, for all `a, b`
    (the Coq hypothesis `a ≤ b` is not needed). -/
theorem Cintf_exp_cov (F : ℝ → ℂ) (hF : Continuous F) (a b : ℝ) :
    ∫ t in a..b, F (Real.exp t) * (Real.exp t : ℂ) = ∫ u in Real.exp a..Real.exp b, F u := by
  have := intervalIntegral.integral_comp_smul_deriv (a := a) (b := b) (f := Real.exp)
    (f' := Real.exp) (g := F) (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn hF
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Function.comp_apply]
  rw [mul_comm]; rfl

/-- `Cintf_exp_cov` in the Coq `Cintf` vocabulary. -/
theorem Cintf_exp_cov_Cintf (F : ℝ → ℂ) (hF : Continuous F) (a b : ℝ) :
    Cintf (fun t => F (Real.exp t) * (Real.exp t : ℂ)) a b =
      Cintf F (Real.exp a) (Real.exp b) := by
  have hc : Continuous fun t => F (Real.exp t) * (Real.exp t : ℂ) :=
    (hF.comp Real.continuous_exp).mul (Complex.continuous_ofReal.comp Real.continuous_exp)
  rw [Cintf_eq ((Ccont_iff _).2 hc), Cintf_eq ((Ccont_iff _).2 hF), Cintf_exp_cov F hF]

/-- ORACLE: spectral-theory/ExpBridge.v : cell_cov.
    The `t`-cell `[ln(k+1), ln(k+2)]` maps to the `u`-cell `[k+1, k+2]`. -/
theorem cell_cov (F : ℝ → ℂ) (hF : Continuous F) (k : ℕ) :
    ∫ t in Real.log (k + 1)..Real.log (k + 2), F (Real.exp t) * (Real.exp t : ℂ) =
      ∫ u in ((k : ℝ) + 1)..((k : ℝ) + 2), F u := by
  rw [Cintf_exp_cov F hF, Real.exp_log (by positivity), Real.exp_log (by positivity)]

/-- `cell_cov` with the Coq `ln` (`= Real.log` on positive reals) and `INR (S k)`. -/
theorem cell_cov_coq (F : ℝ → ℂ) (hF : Continuous F) (k : ℕ) :
    ∫ t in ln ((k + 1 : ℕ) : ℝ)..ln ((k + 2 : ℕ) : ℝ),
        F (Real.exp t) * (Real.exp t : ℂ) =
      ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), F u := by
  rw [ln_of_pos (by positivity), ln_of_pos (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact cell_cov F hF k

end TDLean.Spectral.ExpBridge
