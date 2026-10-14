/-
  TDLean.Spectral.FourierSincCore

  ORACLE: spectral-theory/FourierSincCore.v

  WHAT IS PROVED. For `sinc w := if w = 0 then 1 else sin w / w`:
  * `sinc_0`: `sinc 0 = 1`; `sinc_id`: `sinc w * w = sin w` for all `w`;
  * `continuity_pt_loceq`: continuity at `x` transfers along functions agreeing on a ball
    around `x`;
  * `sinc_cont_0`, `sinc_cont`: `sinc` is continuous at `0` and everywhere;
  * `sinc_pos`: `0 < sinc w` for `-π < w < π`.

  IDENTIFICATIONS WITH MATHLIB. The Coq `sinc` is literally mathlib's `Real.sinc`
  (`sinc_eq_real_sinc`, definitional). Continuity is `Real.continuous_sinc`; the extension at
  `0` is `Real.sinc_eq_dslope : sinc = dslope sin 0`.

  FINDINGS. All six Coq results are true and are ported with the same statements. The file's
  stated application (the localiser `K(y) = (y-x)/sin((x-y)/2) = -2/sinc((y-x)/2)`) is not
  formalised in the Coq file and is not claimed here; note that `K` is the *reciprocal*
  `-2 / sinc w`, not `-2 · sinc w` as the Coq header writes — which is why `sinc_pos` (making
  the reciprocal available on `(-π, π)`) is the relevant fact. We record the honest identity
  `localiser_factor`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace TDLean.Spectral.FourierSincCore

open Real Filter Topology

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc (definition). -/
noncomputable def sinc (w : ℝ) : ℝ := if w = 0 then 1 else sin w / w

/-- The Coq `sinc` is mathlib's `Real.sinc`. -/
theorem sinc_eq_real_sinc : sinc = Real.sinc := rfl

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc_0. -/
theorem sinc_0 : sinc 0 = 1 := by simp [sinc]

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc_id.
`sinc w * w = sin w` for every `w` (at `w = 0` both sides are `0`). -/
theorem sinc_id (w : ℝ) : sinc w * w = sin w := by
  unfold sinc
  split_ifs with h
  · simp [h]
  · field_simp

/-- ORACLE: spectral-theory/FourierSincCore.v : continuity_pt_loceq.
If `f = g` on the open ball of radius `d > 0` about `x` and `g` is continuous at `x`, so is
`f`. -/
theorem continuity_pt_loceq (f g : ℝ → ℝ) (x d : ℝ) (hd : 0 < d)
    (heq : ∀ y, |y - x| < d → f y = g y) (hg : ContinuousAt g x) : ContinuousAt f x := by
  refine hg.congr ?_
  have : Metric.ball x d ∈ 𝓝 x := Metric.ball_mem_nhds x hd
  filter_upwards [this] with y hy
  exact (heq y (by simpa [Real.dist_eq] using hy)).symm

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc_cont_0. -/
theorem sinc_cont_0 : ContinuousAt sinc 0 := Real.continuous_sinc.continuousAt

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc_cont. -/
theorem sinc_cont : Continuous sinc := Real.continuous_sinc

/-- ORACLE: spectral-theory/FourierSincCore.v : sinc_pos.
`0 < sinc w` on `(-π, π)`. -/
theorem sinc_pos (w : ℝ) (hlo : -π < w) (hhi : w < π) : 0 < sinc w := by
  unfold sinc
  split_ifs with h
  · exact one_pos
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have : 0 < sin (-w) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_neg] at this
    exact div_pos_of_neg_of_neg (by linarith) hneg
  · exact div_pos (sin_pos_of_pos_of_lt_pi hpos hhi) hpos

/-- The localiser factor of the header: for `x ≠ y` with `|y - x| < 2π`,
`(y - x) / sin ((x - y) / 2) = -2 / sinc ((y - x) / 2)`, and the right side is defined
(denominator positive) on the whole period. -/
theorem localiser_factor (x y : ℝ) (hne : y ≠ x) (hlt : |y - x| < 2 * π) :
    (y - x) / sin ((x - y) / 2) = -2 / sinc ((y - x) / 2) := by
  have hw : (y - x) / 2 ≠ 0 := by
    intro h; apply hne; linarith [show y - x = 0 by linarith]
  have hs : sin ((y - x) / 2) ≠ 0 := by
    have hp := sinc_pos ((y - x) / 2) (by linarith [neg_abs_le (y - x)])
      (by linarith [le_abs_self (y - x)])
    intro h0
    have := sinc_id ((y - x) / 2)
    rw [h0] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact hw h1
  have hxy : (x - y) / 2 = -((y - x) / 2) := by ring
  rw [hxy, sin_neg, sinc, if_neg hw]
  field_simp

end TDLean.Spectral.FourierSincCore
