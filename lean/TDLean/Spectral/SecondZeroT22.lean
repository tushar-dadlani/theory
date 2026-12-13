/-
  TDLean.Spectral.SecondZeroT22

  ORACLE: spectral-theory/SecondZeroT22.v

  WHAT THE ROCQ FILE PROVES. It turns the boolean check `SecondZeroChk22.chk22` (a 512-panel
  interval Simpson sum of `gint 22` on `[0, 2]`) into a sign: `pos512 : 0 < 512`,
  `h22 : 1/256 = 2/512` (as reals), `ssum22_b : ssum (gint 22) 0 (2/512) 512 ≤ 0.001032517`
  (from `chk22` by `Issum_sound`), and `xir_22_pos : 0 < xir 22` (`ReTC_simpson` at `L = 2`,
  `M4fin 22 ≤ 2040`, truncation `≤ 4·10⁻¹¹`, then `xir_pos_of_gen`).

  PORT. All four are ported with their names.
  * `pos512`, `h22`: confirmed.
  * `ssum22_b`: confirmed UNCONDITIONALLY. The Rocq proof goes through `chk22`, which is
    pending in Lean (`SecondZeroChk22.chk22_statement`, a run of Rocq's evaluator); but its
    conclusion is proved by an independent kernel-checked certificate
    (`SecondZeroChk22.ssum22_le`, 64 blocks of the integer evaluator), and that is what is used.
  * `xir_22_pos`: confirmed; the proof below is the Rocq one (`ReTC_simpson`, `M4fin_22`,
    `ET_ub2`, `xir_pos_of_gen`) on top of `ssum22_b`. It coincides with
    `SecondZeroChk22.xir_22_pos`.

  FINDINGS. True as stated. The Rocq header's budget (`ssum + err ≤ 0.0010325184` against the
  threshold `2/1937 ≈ 0.0010325245`) is the arithmetic the proof checks. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SecondZeroChk22
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ReTCSimpson

namespace TDLean.Spectral.SecondZeroT22

open Real
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.IntegrandLip (gint)

/-- ORACLE: spectral-theory/SecondZeroT22.v : pos512. `0 < 512` in `ℕ`. -/
theorem pos512 : (0 : ℕ) < 512 := by norm_num

/-- ORACLE: spectral-theory/SecondZeroT22.v : h22. `1/256 = 2/512` as reals. -/
theorem h22 : (((1 / 256 : ℚ)) : ℝ) = 2 / ((512 : ℕ) : ℝ) := by
  push_cast; norm_num

/-- ORACLE: spectral-theory/SecondZeroT22.v : ssum22_b.
`ssum (gint 22) 0 (2/512) 512 ≤ 0.001032517`, unconditional (`SecondZeroChk22.ssum22_le`). -/
theorem ssum22_b :
    TDLean.Spectral.SimpsonQuad.ssum (gint 22) 0 (2 / ((512 : ℕ) : ℝ)) 512
      ≤ (((1032517 / 1000000000 : ℚ)) : ℝ) := by
  have e : (2 / ((512 : ℕ) : ℝ)) = 1 / 256 := by push_cast; norm_num
  rw [e]
  push_cast
  exact SecondZeroChk22.ssum22_le

/-- ORACLE: spectral-theory/SecondZeroT22.v : xir_22_pos.
**`0 < Ξ(22)`**, by the Rocq proof (`ReTC_simpson`, `M4fin 22 ≤ 2040`, truncation
`≤ 4·10⁻¹¹`) from `ssum22_b`. -/
theorem xir_22_pos : 0 < xir 22 := by
  have HE := ReTCSimpson.ReTC_simpson 22 2 512 pos512 (by norm_num)
  have HS := ssum22_b
  have HM := XirConstants.M4fin_22
  have HT := XirConstants.ET_ub2
  have HM0 := IntegrandLip4.M4fin_nonneg 22
  have Hq : IntegrandLip4.M4fin 22 * 2 ^ 5 / (720 * ((512 : ℕ) : ℝ) ^ 4)
      ≤ 2040 * 2 ^ 5 / (720 * ((512 : ℕ) : ℝ) ^ 4) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right HM (by norm_num)
  refine XirSignChange.xir_pos_of_gen 22 _ _ HE ?_ (by norm_num)
  push_cast at HS Hq ⊢
  norm_num at HS Hq ⊢
  linarith

end TDLean.Spectral.SecondZeroT22
