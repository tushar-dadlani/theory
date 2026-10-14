/-
  TDLean.Spectral.CTruncDisk

  ORACLE: spectral-theory/CTruncDisk.v

  WHAT THE ROCQ FILE PROVES. The truncated disk `TruncDisk R δ = {z : |z| < R, −δ < Re z}` (an
  open disk intersected with an open half-plane) is `Convex` and `Open` in the sense of
  `CPrimConv` (`TruncDisk_convex`, `TruncDisk_open`), with helpers `|Re c| ≤ |c|`
  (`Rabs_Re_le_Cmod`), two `C`-algebra simplifications (`Cadd_diff`, `Cminus_C0_r`) and the
  real parts of a segment point and a difference (`Re_seg`, `Re_Cminus`).

  MATHLIB IDENTIFICATIONS. The region is the repository's `TDLean.Newman.truncDisk R δ =
  ball 0 R ∩ {z | −δ < z.re}` (`TruncDisk_eq`), whose module `TDLean.Newman.Region` already
  names this file as its oracle and proves `Convex ℝ` (`convex_ball` ∩
  `convex_halfSpace_re_gt`) and `IsOpen`. The Rocq-style statements are obtained from these
  through `CPrimConv.Convex_iff` and `CPrimConv.Open_iff`. `Rabs_Re_le_Cmod` is mathlib's
  `Complex.abs_re_le_norm`.

  FINDINGS. All true as stated; no hypothesis on `R`, `δ` is needed (for `R ≤ 0` the region
  is empty). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimConv
import TDLean.Newman.Region

namespace TDLean.Spectral.CTruncDisk

open Complex TDLean.Spectral.CPathIntegral TDLean.Spectral.CPrimConv

/-- ORACLE: spectral-theory/CTruncDisk.v : Rabs_Re_le_Cmod. `|Re c| ≤ |c|`. -/
theorem Rabs_Re_le_Cmod (c : ℂ) : |c.re| ≤ ‖c‖ := abs_re_le_norm c

/-- ORACLE: spectral-theory/CTruncDisk.v : Cadd_diff. -/
theorem Cadd_diff (z w : ℂ) : z + (w - z) = w := add_sub_cancel z w

/-- ORACLE: spectral-theory/CTruncDisk.v : Cminus_C0_r. -/
theorem Cminus_C0_r (c : ℂ) : c - 0 = c := sub_zero c

/-- ORACLE: spectral-theory/CTruncDisk.v : Re_seg. -/
theorem Re_seg (a b : ℂ) (s : ℝ) : (seg a b s).re = a.re + s * (b.re - a.re) := by
  simp [seg]

/-- ORACLE: spectral-theory/CTruncDisk.v : Re_Cminus. -/
theorem Re_Cminus (a b : ℂ) : (a - b).re = a.re - b.re := sub_re a b

/-- ORACLE: spectral-theory/CTruncDisk.v : TruncDisk. `|z| < R ∧ −δ < Re z`. -/
def TruncDisk (R delta : ℝ) (z : ℂ) : Prop := ‖z‖ < R ∧ -delta < z.re

/-- Bridge: Rocq's `TruncDisk` is the repository's `TDLean.Newman.truncDisk`. -/
theorem TruncDisk_eq (R delta : ℝ) :
    TruncDisk R delta = (· ∈ TDLean.Newman.truncDisk R delta) := by
  funext z
  simp [TruncDisk, TDLean.Newman.truncDisk, Metric.mem_ball, dist_zero_right]

/-- ORACLE: spectral-theory/CTruncDisk.v : TruncDisk_convex.
From `TDLean.Newman.convex_truncDisk` through `CPrimConv.Convex_iff`. -/
theorem TruncDisk_convex (R delta : ℝ) : Convex (TruncDisk R delta) := by
  rw [TruncDisk_eq, Convex_iff]; exact TDLean.Newman.convex_truncDisk R delta

/-- ORACLE: spectral-theory/CTruncDisk.v : TruncDisk_open.
From `TDLean.Newman.isOpen_truncDisk` through `CPrimConv.Open_iff`. -/
theorem TruncDisk_open (R delta : ℝ) : Open (TruncDisk R delta) := by
  rw [TruncDisk_eq, Open_iff]; exact TDLean.Newman.isOpen_truncDisk R delta

/-- Non-vacuity: `0` lies in `TruncDisk R δ` for `R, δ > 0`. -/
theorem TruncDisk_zero {R delta : ℝ} (hR : 0 < R) (hd : 0 < delta) : TruncDisk R delta 0 := by
  simp [TruncDisk, hR, hd]

end TDLean.Spectral.CTruncDisk
