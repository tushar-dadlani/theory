/-
  TDLean.Spectral.ThirdZeroT26

  ORACLE: spectral-theory/ThirdZeroT26.v

  WHAT THE ROCQ FILE PROVES. It turns the boolean check `ThirdZeroChk26.chk26` (a 1024-panel
  interval Simpson sum of `gint 26` on `[0, 2]`) into a sign: `pos1024 : 0 < 1024`,
  `h26 : 1/512 = 2/1024` (as reals), `ssum26_b : 0.0007393721 ≤ ssum (gint 26) 0 (2/1024) 1024`
  (from `chk26` by `Issum_sound`), and `xir_26_neg : xir 26 < 0` (`ReTC_simpson` at `L = 2`,
  `M4fin 26 ≤ 3360`, truncation `≤ 4·10⁻¹¹`, then `xir_neg_of_gen`).

  PORT. All four are ported with their names.
  * `pos1024`, `h26`: confirmed.
  * `ssum26_b`: confirmed UNCONDITIONALLY. `chk26` is pending in Lean
    (`ThirdZeroChk26.chk26_statement`), but its conclusion is proved by an independent
    kernel-checked certificate (`ThirdZeroChk26.ssum26_ge`, 128 blocks), which is used here.
  * `xir_26_neg`: confirmed; the proof below is the Rocq one (`ReTC_simpson`, `M4fin_26`,
    `ET_ub2`, `xir_neg_of_gen`) on top of `ssum26_b`. It coincides with
    `ThirdZeroChk26.xir_26_neg` (and with the cheap route `ThirdZeroCheap.xir_26_neg_cheap`).

  FINDINGS. True as stated; the margin (`≈ 3.9·10⁻¹⁰` after the error) is what the final
  `linarith` consumes. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThirdZeroChk26
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ReTCSimpson

namespace TDLean.Spectral.ThirdZeroT26

open Real
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.IntegrandLip (gint)

/-- ORACLE: spectral-theory/ThirdZeroT26.v : pos1024. `0 < 1024` in `ℕ`. -/
theorem pos1024 : (0 : ℕ) < 1024 := by norm_num

/-- ORACLE: spectral-theory/ThirdZeroT26.v : h26. `1/512 = 2/1024` as reals. -/
theorem h26 : (((1 / 512 : ℚ)) : ℝ) = 2 / ((1024 : ℕ) : ℝ) := by
  push_cast; norm_num

/-- ORACLE: spectral-theory/ThirdZeroT26.v : ssum26_b.
`0.0007393721 ≤ ssum (gint 26) 0 (2/1024) 1024`, unconditional (`ThirdZeroChk26.ssum26_ge`). -/
theorem ssum26_b :
    (((7393721 / 10000000000 : ℚ)) : ℝ)
      ≤ TDLean.Spectral.SimpsonQuad.ssum (gint 26) 0 (2 / ((1024 : ℕ) : ℝ)) 1024 := by
  have e : (2 / ((1024 : ℕ) : ℝ)) = 1 / 512 := by push_cast; norm_num
  rw [e]
  push_cast
  exact ThirdZeroChk26.ssum26_ge

/-- ORACLE: spectral-theory/ThirdZeroT26.v : xir_26_neg.
**`Ξ(26) < 0`**, by the Rocq proof (`ReTC_simpson`, `M4fin 26 ≤ 3360`, truncation
`≤ 4·10⁻¹¹`) from `ssum26_b`. -/
theorem xir_26_neg : xir 26 < 0 := by
  have HE := ReTCSimpson.ReTC_simpson 26 2 1024 pos1024 (by norm_num)
  have HS := ssum26_b
  have HM := XirConstants.M4fin_26
  have HT := XirConstants.ET_ub2
  have HM0 := IntegrandLip4.M4fin_nonneg 26
  have Hq : IntegrandLip4.M4fin 26 * 2 ^ 5 / (720 * ((1024 : ℕ) : ℝ) ^ 4)
      ≤ 3360 * 2 ^ 5 / (720 * ((1024 : ℕ) : ℝ) ^ 4) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right HM (by norm_num)
  refine XirSignChange.xir_neg_of_gen 26 _ _ HE ?_ (by norm_num)
  push_cast at HS Hq ⊢
  norm_num at HS Hq ⊢
  linarith

end TDLean.Spectral.ThirdZeroT26
