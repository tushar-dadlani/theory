/-
  TDLean.Spectral.LogBaseChange

  ORACLE: spectral-theory/LogBaseChange.v

  What the Rocq file proves. With `logb b x := ln x / ln b`: `ln b > 0` and `ln b ≠ 0` for
  `b > 1` (`ln_gt0`, `ln_ne0`), `1 < π` and `ln π > 0`, `ln π ≠ 0`, `ln 10 ≠ 0`;
  `ln 10 = ln 2 + ln 5` (`ln10_split`); change of base `logb b x = logb b c * logb c x` for
  `b, c > 1`, `x > 0` (`logb_change`); `log_π e = 1 / ln π` and its two restatements; the
  identities `log₁₀ π · log_π e = log₁₀ e`, `log₁₀ π / log₁₀ e = ln π`,
  `ln π = log₁₀ π · (ln 2 + ln 5)`; and the conjunction `four_constants_collapse`.
  All 14 results are ported. They are field identities about `log`; nothing in the file is
  number-theoretic (the header's remark on "base 10" is commentary, and `ln10_split` is
  `log (2·5) = log 2 + log 5`).

  mathlib identifications. Rocq's `logb` (`logb_coq`, over Rocq's `ln`, `CoqReals.ln`) is
  mathlib's `Real.logb` on positive arguments (`logb_coq_eq`); every argument in the file is
  positive, so the results are stated over `Real.logb` and `Real.log`. `logb_change` is
  mathlib's `Real.mul_logb`; `logPI_e_inv` is `Real.logb` at `exp 1`.

  Findings. All true as stated. `logb_change` needs neither `1 < b` nor `0 < x` (mathlib's
  `Real.mul_logb` asks only `c ≠ 0, 1, -1`); the Rocq hypotheses are kept, unused.
  For `x ≤ 0` Rocq's `logb b x = 0` while `Real.logb b x = log |x| / log b`
  (`logb_coq_of_nonpos`), so the two differ off the positive axis; nothing here uses that region. `π > 1` is taken from the
  repository's certified `CertifiedPi.PI_lower`. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.LnConstants
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace TDLean.Spectral.LogBaseChange

open Real

/-- ORACLE: spectral-theory/LogBaseChange.v : logb. Rocq's `logb b x := ln x / ln b`,
over Rocq's `ln` (`0` on `(-∞, 0]`). -/
noncomputable def logb_coq (b x : ℝ) : ℝ := CoqReals.ln x / CoqReals.ln b

/-- Bridge: Rocq's `logb` is mathlib's `Real.logb` on positive arguments. -/
theorem logb_coq_eq {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : logb_coq b x = Real.logb b x := by
  rw [logb_coq, CoqReals.ln_of_pos hb, CoqReals.ln_of_pos hx, Real.logb]

/-- Off the positive axis the two differ: Rocq's `logb b x = 0` for `x ≤ 0`. -/
theorem logb_coq_of_nonpos (b : ℝ) {x : ℝ} (hx : x ≤ 0) : logb_coq b x = 0 := by
  rw [logb_coq, CoqReals.ln_of_nonpos hx, zero_div]

/-- ORACLE: spectral-theory/LogBaseChange.v : ln_gt0. -/
theorem ln_gt0 (b : ℝ) (hb : 1 < b) : 0 < Real.log b := Real.log_pos hb

/-- ORACLE: spectral-theory/LogBaseChange.v : ln_ne0. -/
theorem ln_ne0 (b : ℝ) (hb : 1 < b) : Real.log b ≠ 0 := (ln_gt0 b hb).ne'

/-- ORACLE: spectral-theory/LogBaseChange.v : one_lt_PI. -/
theorem one_lt_PI : 1 < π := by
  have := CertifiedPi.PI_lower; linarith

/-- ORACLE: spectral-theory/LogBaseChange.v : lnPI_gt0. -/
theorem lnPI_gt0 : 0 < Real.log π := ln_gt0 _ one_lt_PI

/-- ORACLE: spectral-theory/LogBaseChange.v : lnPI_ne0. -/
theorem lnPI_ne0 : Real.log π ≠ 0 := ln_ne0 _ one_lt_PI

/-- ORACLE: spectral-theory/LogBaseChange.v : ln10_ne0. -/
theorem ln10_ne0 : Real.log 10 ≠ 0 := ln_ne0 _ (by norm_num)

/-- ORACLE: spectral-theory/LogBaseChange.v : ln10_split. -/
theorem ln10_split : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

/-- ORACLE: spectral-theory/LogBaseChange.v : logb_change.
Change of base; this is mathlib's `Real.mul_logb`. -/
theorem logb_change (b c x : ℝ) (_hb : 1 < b) (hc : 1 < c) (_hx : 0 < x) :
    Real.logb b x = Real.logb b c * Real.logb c x :=
  (Real.mul_logb (by linarith) hc.ne' (by linarith)).symm

/-- ORACLE: spectral-theory/LogBaseChange.v : logPI_e_inv. -/
theorem logPI_e_inv : Real.logb π (exp 1) = (Real.log π)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

/-- ORACLE: spectral-theory/LogBaseChange.v : lnPI_logPI_e. -/
theorem lnPI_logPI_e : Real.log π * Real.logb π (exp 1) = 1 := by
  rw [logPI_e_inv, mul_inv_cancel₀ lnPI_ne0]

/-- ORACLE: spectral-theory/LogBaseChange.v : log10_e_factor. -/
theorem log10_e_factor :
    Real.logb 10 π * Real.logb π (exp 1) = Real.logb 10 (exp 1) :=
  (logb_change _ _ _ (by norm_num) one_lt_PI (exp_pos 1)).symm

/-- ORACLE: spectral-theory/LogBaseChange.v : logPI_of_ratio. -/
theorem logPI_of_ratio : Real.logb 10 π / Real.logb 10 (exp 1) = Real.log π := by
  rw [Real.logb, Real.logb, Real.log_exp]
  field_simp [ln10_ne0]

/-- ORACLE: spectral-theory/LogBaseChange.v : lnPI_from_log10. -/
theorem lnPI_from_log10 : Real.log π = Real.logb 10 π * (Real.log 2 + Real.log 5) := by
  rw [← ln10_split, Real.logb, div_mul_cancel₀ _ ln10_ne0]

/-- ORACLE: spectral-theory/LogBaseChange.v : four_constants_collapse. -/
theorem four_constants_collapse :
    Real.logb 10 π = Real.log π / (Real.log 2 + Real.log 5)
    ∧ Real.logb 10 (exp 1) = (Real.log 2 + Real.log 5)⁻¹
    ∧ Real.logb π (exp 1) = (Real.log π)⁻¹
    ∧ Real.logb 10 π * Real.logb π (exp 1) = Real.logb 10 (exp 1) := by
  refine ⟨?_, ?_, logPI_e_inv, log10_e_factor⟩
  · rw [← ln10_split, Real.logb]
  · rw [← ln10_split, Real.logb, Real.log_exp, one_div]

/-- The same four constants through Rocq's own `logb` (bridge check). -/
theorem four_constants_collapse_coq :
    logb_coq 10 π = Real.log π / (Real.log 2 + Real.log 5)
    ∧ logb_coq π (exp 1) = (Real.log π)⁻¹ := by
  rw [logb_coq_eq (by norm_num) pi_pos, logb_coq_eq pi_pos (exp_pos 1)]
  exact ⟨four_constants_collapse.1, logPI_e_inv⟩

end TDLean.Spectral.LogBaseChange
