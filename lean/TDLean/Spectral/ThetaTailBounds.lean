/-
  TDLean.Spectral.ThetaTailBounds

  ORACLE: spectral-theory/ThetaTailBounds.v

  WHAT IS PROVED. A two-sided exponential enclosure of `ψ(t) = Σ_{n≥1} e^{−πn²t}`
  (`RiemannPsi.Psi`): the first term is a lower bound for `t > 0` (`Psi_lower`), and for
  `t ≥ 1` the geometric bound `RiemannPsi.Psi_upper` with constant denominator gives
  `ψ(t) ≤ e^{−πt}/(1 − e^{−π})` (`Psi_upper1`); bundled in `Psi_enclosure`. Plus monotonicity
  of `exp` (`exp_le_mono`). All 4 Rocq results ported with their names.

  BEYOND ROCQ.
  * `one_div_one_sub_exp_neg_pi_lt`: the constant `1/(1 − e^{−π})` is `< 20/19` (from
    `e^π > e^3 > 20`), so `Psi_enclosure_numeric`: `e^{−πt} ≤ ψ(t) ≤ (20/19) e^{−πt}` on
    `t ≥ 1`. (The Rocq comment's `1.046…` is `1/(1 − e^{−π}) ≈ 1.0452`; not claimed there.)
  * `tendsto_Psi_mul_exp`: `ψ(t) e^{πt} → 1` as `t → ∞`, i.e. `ψ(t) ~ e^{−πt}` (the comment's
    "`ψ(x) = e^{−πx}(1 + o(1))`"; the `O(e^{−3πx})` rate is not proved, here or in Rocq).
  * `ψ` is the repository's `TDLean.FE.psiNat` (`RiemannPsi.Psi_eq_psiNat`).

  FINDINGS. All true as stated, none vacuous. The header's framing (stage 1 of exhibiting the
  first nontrivial zero of ζ by quadrature) is commentary: the file proves bounds on `ψ` only,
  nothing about zeros of ζ. `exp_le_mono` is `Real.exp_le_exp.2`. Axioms: Rocq classical
  `Reals`; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannPsi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace TDLean.Spectral.ThetaTailBounds

open Real Filter Topology TDLean.Spectral.JacobiTheta TDLean.Spectral.RiemannPsi

/-- ORACLE: spectral-theory/ThetaTailBounds.v : exp_le_mono. -/
theorem exp_le_mono (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/ThetaTailBounds.v : Psi_lower.
`e^{−πt} ≤ ψ(t)` for `t > 0` (the first term of the series). -/
theorem Psi_lower (t : ℝ) (Ht : 0 < t) : Real.exp (-(π * t)) ≤ Psi t := by
  rw [Psi_eq_tsum]
  have h := (summable_theta_term t Ht).le_tsum 0 (fun j _ => (theta_term_pos t j).le)
  simpa [theta_term] using h

theorem exp_neg_pi_lt_one : Real.exp (-π) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])

/-- ORACLE: spectral-theory/ThetaTailBounds.v : Psi_upper1.
`ψ(t) ≤ e^{−πt}/(1 − e^{−π})` for `t ≥ 1`. -/
theorem Psi_upper1 (t : ℝ) (Ht1 : 1 ≤ t) :
    Psi t ≤ Real.exp (-(π * t)) / (1 - Real.exp (-π)) := by
  have Ht : 0 < t := by linarith
  refine (Psi_upper t Ht).trans ?_
  have hq : Real.exp (-(π * t)) ≤ Real.exp (-π) :=
    exp_le_mono _ _ (by nlinarith [Real.pi_pos])
  have hden : 0 < 1 - Real.exp (-π) := by linarith [exp_neg_pi_lt_one]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden (by linarith)

/-- ORACLE: spectral-theory/ThetaTailBounds.v : Psi_enclosure. -/
theorem Psi_enclosure (t : ℝ) (Ht1 : 1 ≤ t) :
    Real.exp (-(π * t)) ≤ Psi t ∧ Psi t ≤ Real.exp (-(π * t)) / (1 - Real.exp (-π)) :=
  ⟨Psi_lower t (by linarith), Psi_upper1 t Ht1⟩

/-! ## Beyond Rocq: the numerical constant and the asymptotic -/

/-- `e^{−π} < 1/20` (since `e^π > e^3 > 20`). -/
theorem exp_neg_pi_lt : Real.exp (-π) < 1 / 20 := by
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    norm_num at h2 ⊢; linarith
  have hπ : Real.exp 3 < Real.exp π := Real.exp_lt_exp.2 Real.pi_gt_three
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

/-- The enclosure constant: `1/(1 − e^{−π}) < 20/19`. -/
theorem one_div_one_sub_exp_neg_pi_lt : 1 / (1 - Real.exp (-π)) < 20 / 19 := by
  have h := exp_neg_pi_lt
  have hpos := Real.exp_pos (-π)
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- `e^{−πt} ≤ ψ(t) ≤ (20/19) e^{−πt}` for `t ≥ 1`. -/
theorem Psi_enclosure_numeric (t : ℝ) (Ht1 : 1 ≤ t) :
    Real.exp (-(π * t)) ≤ Psi t ∧ Psi t ≤ 20 / 19 * Real.exp (-(π * t)) := by
  refine ⟨Psi_lower t (by linarith), (Psi_upper1 t Ht1).trans ?_⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right one_div_one_sub_exp_neg_pi_lt.le (Real.exp_pos _).le

/-- **`ψ(t) ~ e^{−πt}`**: `ψ(t) e^{πt} → 1` as `t → ∞`. -/
theorem tendsto_Psi_mul_exp :
    Tendsto (fun t => Psi t * Real.exp (π * t)) atTop (𝓝 1) := by
  have hq : Tendsto (fun t => Real.exp (-(π * t))) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(π * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    exact Real.tendsto_exp_atBot.comp this
  have hup : Tendsto (fun t => 1 / (1 - Real.exp (-(π * t)))) atTop (𝓝 1) := by
    have := (hq.const_sub 1).inv₀ (by norm_num)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have := mul_le_mul_of_nonneg_right (Psi_lower t ht) (Real.exp_pos (π * t)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := mul_le_mul_of_nonneg_right (Psi_upper t ht) (Real.exp_pos (π * t)).le
    have hden : 0 < 1 - Real.exp (-(π * t)) := by linarith [theta_ratio_lt1 t ht]
    refine h.trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end TDLean.Spectral.ThetaTailBounds
