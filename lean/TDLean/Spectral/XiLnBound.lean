/-
  TDLean.Spectral.XiLnBound

  ORACLE: spectral-theory/XiLnBound.v

  WHAT THE ROCQ FILE PROVES. For `ξ = XiC` (`RiemannXiEntire.XiC = TDLean.FE.xi`) and
  `Lxi t = log M0 + 2 log (t + 1) + (t + 1)/2 · log ((t + 1)/π)` (`M0 = XiHgrow.M0`):
  * `ln_zero` (`ln 0 = 0`), `M0_gt1`, `Lxi_nonneg` (`t ≥ 8`), `XiM_eq`
    (`4 XiM t = 2 + 4 (t + 1)² Tgb (t + 1)`), `XiM_pos`;
  * `XiM_ln_bound`: `log XiM t ≤ Lxi t` for `t ≥ 8` (from `XiHgrow.ln4XiM_bound`);
  * **`xi_ln_bound`**: `log ‖ξ z‖ ≤ Lxi ‖z‖` for `‖z‖ ≥ 8`, zeros included (`log 0 = 0`).
  All 7 results and the definition `Lxi` are ported. `ln` is `Real.log` throughout: every
  argument is positive except `‖ξ z‖ = 0`, where Rocq's `ln`, `CoqReals.ln` and `Real.log`
  all give `0` (`ln_zero`, `Real.log_zero`), so the statements mean the same.

  TRANSCRIPTION FINDING. Rocq's `XiM_pos` is for every real `t`, true there only because
  Rocq's `Rpower x y = exp (y ln x)` is positive for `x ≤ 0`. With mathlib's `rpow`
  (`XiGrowthBound.Tgb`) it is FALSE for `t = −3` (`XiM_neg3 : XiM (−3) < 0`, since
  `(−2/π)^(−1) = −π/2`); it is ported for `t ≥ −1` (`XiM_pos`), which is all the file uses
  (`t ≥ 8`).

  BEYOND ROCQ.
  * `Lxi_le`: `Lxi t ≤ (|log M0| + 3) · t log t` for `t ≥ 8`, hence
    `xi_ln_bound_tlogt`: `log ‖ξ z‖ ≤ (|log M0| + 3) ‖z‖ log ‖z‖` for `‖z‖ ≥ 8` — the upper
    half of "ξ has order 1" in its sharp `O(r log r)` form (`XiGrowthBound.XiC_order1_bound`
    is `≤ 4(r + 2) log(r + 2)`).
  * `xi_ln_bound_FE`: the same bound for the repository's `TDLean.FE.xi`.

  FINDINGS. All true and unconditional (no hypotheses besides `t ≥ 8`); nothing about the
  location of zeros. The header is accurate: `XiGrowthBound`'s Rocq file announced such a
  bound without proving it. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.XiLnBound

open Real
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.XiGrowthBound (Tgb)
open TDLean.Spectral.XiHgrow (M0 Kc Kc_pos)

/-- ORACLE: spectral-theory/XiLnBound.v : ln_zero. Rocq's `ln 0 = 0` (also `Real.log 0 = 0`). -/
theorem ln_zero : CoqReals.ln 0 = 0 := CoqReals.ln_of_nonpos le_rfl

/-- ORACLE (definition): spectral-theory/XiLnBound.v : Lxi.
`log M0 + 2 log (t + 1) + (t + 1)/2 · log ((t + 1)/π)`. -/
noncomputable def Lxi (t : ℝ) : ℝ :=
  Real.log M0 + 2 * Real.log (t + 1) + (t + 1) / 2 * Real.log ((t + 1) / π)

/-- ORACLE: spectral-theory/XiLnBound.v : M0_gt1. -/
theorem M0_gt1 : 1 < M0 := by unfold M0; linarith [Kc_pos]

/-- ORACLE: spectral-theory/XiLnBound.v : Lxi_nonneg. `0 ≤ Lxi t` for `t ≥ 8`. -/
theorem Lxi_nonneg (t : ℝ) (Ht : 8 ≤ t) : 0 ≤ Lxi t := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have H1 : 0 ≤ Real.log M0 := Real.log_nonneg M0_gt1.le
  have H2 : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  have H3 : 0 ≤ Real.log ((t + 1) / π) :=
    Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith)
  unfold Lxi
  have : 0 ≤ (t + 1) / 2 * Real.log ((t + 1) / π) := by positivity
  linarith

/-- ORACLE: spectral-theory/XiLnBound.v : XiM_eq. `4 XiM t = 2 + 4 (t + 1)² Tgb (t + 1)`. -/
theorem XiM_eq (t : ℝ) : 4 * XiM t = 2 + 4 * (t + 1) ^ 2 * Tgb (t + 1) := by
  unfold XiM; ring

/-- ORACLE: spectral-theory/XiLnBound.v : XiM_pos.
`0 < XiM t`, here for `t ≥ −1` (Rocq: every `t`, by Rocq's `Rpower`; false with `rpow`:
`XiM_neg3`). -/
theorem XiM_pos (t : ℝ) (Ht : -1 ≤ t) : 0 < XiM t := by
  have := XiGrowthBound.Tgb_nonneg (t + 1) (by linarith)
  unfold XiM; positivity

/-- Rocq's unrestricted `XiM_pos` fails with mathlib's `rpow`: `XiM (−3) < 0`. -/
theorem XiM_neg3 : XiM (-3) < 0 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hA : 1 ≤ (1 - Real.exp (-π))⁻¹ := by
    have h0 : 0 < Real.exp (-π) := Real.exp_pos _
    have h1 : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; simp; linarith
  have hrp : (-2 / π) ^ (-2 / 2 : ℝ) = -(π / 2) := by
    rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have hE : 2 - π / 2 ≤ Real.exp (-(π / 2)) * Real.exp 1 := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (-(π / 2) + 1)
    linarith
  have hT : Tgb (-2) = -((1 - Real.exp (-π))⁻¹ * (Real.exp (-(π / 2)) * Real.exp 1)) := by
    unfold Tgb
    rw [show (-2 : ℝ) / 2 = -2 / 2 from rfl, hrp, show -((-2 : ℝ) / 2) = 1 by norm_num]
    field_simp
  unfold XiM
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, hT]
  have hpos : 0 < Real.exp (-(π / 2)) * Real.exp 1 := by positivity
  nlinarith [mul_le_mul hA hE (by linarith) (by linarith)]

/-- ORACLE: spectral-theory/XiLnBound.v : XiM_ln_bound. `log XiM t ≤ Lxi t` for `t ≥ 8`. -/
theorem XiM_ln_bound (t : ℝ) (Ht : 8 ≤ t) : Real.log (XiM t) ≤ Lxi t := by
  have HXM := XiM_pos t (by linarith)
  refine (Real.log_le_log HXM (by linarith : XiM t ≤ 4 * XiM t)).trans ?_
  rw [XiM_eq t]
  exact XiHgrow.ln4XiM_bound (t + 1) (by linarith)

/-- ORACLE: spectral-theory/XiLnBound.v : xi_ln_bound.
`log ‖ξ z‖ ≤ Lxi ‖z‖` for `‖z‖ ≥ 8` (at a zero: `log 0 = 0 ≤ Lxi`). -/
theorem xi_ln_bound (z : ℂ) (Hz : 8 ≤ ‖z‖) : Real.log ‖XiC z‖ ≤ Lxi ‖z‖ := by
  have Hmul : ‖XiC z‖ ≤ XiM ‖z‖ := XiGrowthBound.XiC_growth z
  rcases (norm_nonneg (XiC z)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]; exact Lxi_nonneg _ Hz
  · exact (Real.log_le_log hpos Hmul).trans (XiM_ln_bound _ Hz)

/-- The same with Rocq's `ln` (`CoqReals.ln`). -/
theorem xi_ln_bound_coq (z : ℂ) (Hz : 8 ≤ ‖z‖) : CoqReals.ln ‖XiC z‖ ≤ Lxi ‖z‖ := by
  rcases (norm_nonneg (XiC z)).eq_or_lt with h0 | hpos
  · rw [← h0, ln_zero]; exact Lxi_nonneg _ Hz
  · rw [CoqReals.ln_of_pos hpos]; exact xi_ln_bound z Hz

/-! ## Beyond Rocq: the `O(r log r)` form -/

/-- `Lxi t ≤ (|log M0| + 3) · t log t` for `t ≥ 8`. -/
theorem Lxi_le (t : ℝ) (Ht : 8 ≤ t) : Lxi t ≤ (|Real.log M0| + 3) * (t * Real.log t) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have ht0 : 0 < t := by linarith
  have hlt1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_d9]
  have hl1 : Real.log (t + 1) ≤ 2 * Real.log t := by
    rw [← Real.log_rpow ht0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hl2 : Real.log ((t + 1) / π) ≤ Real.log (t + 1) :=
    Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
  have hl20 : 0 ≤ Real.log ((t + 1) / π) :=
    Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith [Real.pi_le_four])
  have htl : 1 ≤ t * Real.log t := by nlinarith
  have h1 : Real.log M0 ≤ |Real.log M0| * (t * Real.log t) := by
    have := abs_nonneg (Real.log M0)
    nlinarith [le_abs_self (Real.log M0)]
  have h3 : (t + 1) / 2 * Real.log ((t + 1) / π) ≤ t * (2 * Real.log t) := by
    have : (t + 1) / 2 ≤ t := by linarith
    exact mul_le_mul this (hl2.trans hl1) hl20 ht0.le
  unfold Lxi
  nlinarith

/-- **`log ‖ξ z‖ ≤ (|log M0| + 3) ‖z‖ log ‖z‖`** for `‖z‖ ≥ 8` (order `≤ 1`, sharp form). -/
theorem xi_ln_bound_tlogt (z : ℂ) (Hz : 8 ≤ ‖z‖) :
    Real.log ‖XiC z‖ ≤ (|Real.log M0| + 3) * (‖z‖ * Real.log ‖z‖) :=
  (xi_ln_bound z Hz).trans (Lxi_le _ Hz)

/-- `xi_ln_bound` for the repository's `ξ = TDLean.FE.xi`. -/
theorem xi_ln_bound_FE (z : ℂ) (Hz : 8 ≤ ‖z‖) : Real.log ‖TDLean.FE.xi z‖ ≤ Lxi ‖z‖ := by
  rw [← RiemannXiEntire.XiC_eq_xi]; exact xi_ln_bound z Hz

end TDLean.Spectral.XiLnBound
