/-
  TDLean.Spectral.FirstZeroT10

  ORACLE: spectral-theory/FirstZeroT10.v

  WHAT THE ROCQ FILE PROVES. It turns the boolean check `FirstZeroChk10.chk10` into a sign:
  `pos64 : 0 < 64`, `h10 : 13/512 = 13/8/64` (as reals), `msum10_b`:
  `msum (gint 10) 0 (13/8/64) 64 ≤ 0.00461` (from `chk10` by `Imsum_sound`), and
  `xir_10_pos : 0 < xir 10` (through `XirSignChange.xir_pos_of` with `Mfin_10`, `ET_ub`:
  `0.00461 + 3.5·(13/8)³/(24·64²) + 6·10⁻⁸ < 1/200.5`). All four are ported.

  METHOD. The check is `FirstZeroChk10.chk10`, already kernel-checked in Lean by a table of
  65 partial sums (one `decide +kernel` per step; no `native_decide`). Here it is only reused:
  `msum10_b` is `FirstZeroChk10.msum10_le` rescaled, and `xir_10_pos` follows the Rocq
  proof through `xir_pos_of`. So `Ξ(10) > 0` is kernel-checked (it coincides with the
  existing `FirstZeroChk10.xir_10_pos`, proved there through `FirstZeroBridge`).

  BEYOND ROCQ. `xi_ne_zero_10 : ξ(½ + 10i) ≠ 0` for the repository's `TDLean.FE.xi`.

  FINDINGS. The header line "0 < xir 12" is a misnomer: the file proves `0 < xir 10` (the
  `t = 12` sign is not in this file). True as stated otherwise; nothing about where zeros
  of `ζ` lie beyond this one nonvanishing. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FirstZeroChk10

namespace TDLean.Spectral.FirstZeroT10

open Real
open TDLean.Spectral.CoherenceSingularity (xir)

/-- ORACLE: spectral-theory/FirstZeroT10.v : pos64. `0 < 64` in `ℕ`. -/
theorem pos64 : (0 : ℕ) < 64 := by norm_num

/-- ORACLE: spectral-theory/FirstZeroT10.v : h10. `13/512 = 13/8/64` as reals. -/
theorem h10 : (((13 / 512 : ℚ)) : ℝ) = 13 / 8 / ((64 : ℕ) : ℝ) := by
  push_cast; norm_num

/-- ORACLE: spectral-theory/FirstZeroT10.v : msum10_b.
The 64-panel midpoint sum of `gint 10` on `[0, 13/8]` is `≤ 461/100000` (kernel-checked
via `FirstZeroChk10.chk10`). -/
theorem msum10_b :
    CompositeQuad.msum (IntegrandLip.gint 10) 0 (13 / 8 / ((64 : ℕ) : ℝ)) 64
      ≤ (((461 / 100000 : ℚ)) : ℝ) := by
  have h := FirstZeroChk10.msum10_le
  have e : (13 / 8 / ((64 : ℕ) : ℝ)) = 13 / 512 := by push_cast; norm_num
  rw [e]
  push_cast
  exact h

/-- ORACLE: spectral-theory/FirstZeroT10.v : xir_10_pos.
**`Ξ(10) > 0`**, kernel-checked: `msum10_b`, `Mfin 10 (13/8) ≤ 7/2` and the tail bound
`≤ 6·10⁻⁸` in `XirSignChange.xir_pos_of`. -/
theorem xir_10_pos : 0 < xir 10 := by
  refine XirSignChange.xir_pos_of 10 (13 / 8) 64 (7 / 2) (6 / 100000000) pos64 (by norm_num)
    XirConstants.Mfin_10 XirConstants.ET_ub (((461 / 100000 : ℚ)) : ℝ) msum10_b ?_
    (by norm_num)
  push_cast
  norm_num

/-- Beyond Rocq: `ξ(½ + 10i) ≠ 0` (`ξ = TDLean.FE.xi`). -/
theorem xi_ne_zero_10 : TDLean.FE.xi (1 / 2 + (10 : ℝ) * Complex.I) ≠ 0 :=
  FirstZeroChk10.xi_ne_zero_10

end TDLean.Spectral.FirstZeroT10
