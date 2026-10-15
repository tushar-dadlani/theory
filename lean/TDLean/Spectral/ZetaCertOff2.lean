/-
  TDLean.Spectral.ZetaCertOff2

  ORACLE: spectral-theory/ZetaCertOff2.v

  WHAT THE ROCQ FILE PROVES.
  * `chkOff2`: the verdict (a `Bool`) of the `σ`-general evaluator `ZetaEncloseS.IzetaS` at
    `σ = 3/2`, `t = 2`, `M = 12`, tail `7/100`: its intervals lie in
    `[0.68, 0.83] × [−0.41, −0.26]`.
  * `zeta_off_line_3half_2`: hence `0.68 ≤ Re ζ(3/2 + 2i) ≤ 0.83` and
    `−0.41 ≤ Im ζ(3/2 + 2i) ≤ −0.26` (Rocq's `zetaC`, via `ZetaSBounds.zetaS_bounds` and
    `ZetaEncloseS.tail_le_S`).
  Both Rocq results are ported with their names.

  METHOD. `chkOff2` is `decide +kernel` (no `native_decide`), evaluating `IzetaS` at `M = 12`
  in Lean's kernel.

  BEYOND ROCQ. `zetaCont_3half_2_bounds`: the same enclosure for the repository's continued
  `ζ = TDLean.Zeta.zetaCont` at `3/2 + 2i`, with `Im ζ(3/2 + 2i) < 0`.

  FINDINGS. True, not vacuous. The header's "first certified value of ζ off the critical line
  in this development" is about the Rocq development; in Lean `ZetaEncloseS` and `ZetaSBounds`
  already certify `ζ(2)` and `ζ(2 + i)` off the line. `3/2 + 2i` lies in `Re s > 1`, where
  `ζ ≠ 0` anyway; nothing about zeros is stated. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CZeta
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.FirstZeroBridge
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.ZetaLineS
import TDLean.Spectral.ZetaEncloseS
import TDLean.Spectral.ZetaSBounds

namespace TDLean.Spectral.ZetaCertOff2

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.ZetaLineS (lineC Dts)
open TDLean.Spectral.ZetaEncloseS (IzetaS tail_le_S)

/-- ORACLE: spectral-theory/ZetaCertOff2.v : chkOff2.
The evaluator's verdict at `3/2 + 2i`, `M = 12`, tail `7/100` (`decide +kernel`). -/
theorem chkOff2 :
    (match IzetaS 80 28 60 40 60 8 5 8 (3 / 2) 2 12 (7 / 100) with
      | some (zr, zi) =>
          (decide ((68 / 100 : ℚ) ≤ zr.ilo) && decide (zr.ihi ≤ (83 / 100 : ℚ))) &&
            (decide ((-41 / 100 : ℚ) ≤ zi.ilo) && decide (zi.ihi ≤ (-26 / 100 : ℚ)))
      | none => false) = true := by
  decide +kernel

/-- ORACLE: spectral-theory/ZetaCertOff2.v : zeta_off_line_3half_2.
`0.68 ≤ Re ζ(3/2 + 2i) ≤ 0.83`, `−0.41 ≤ Im ζ(3/2 + 2i) ≤ −0.26` (Rocq's `zetaC`). -/
theorem zeta_off_line_3half_2 (H0 : 0 < (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)).re)
    (H1 : 1 - lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) ≠ 0) :
    ((68 / 100 : ℝ) ≤ (zetaC (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).re ∧
        (zetaC (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).re ≤ 83 / 100) ∧
      (-(41 / 100 : ℝ) ≤ (zetaC (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).im ∧
        (zetaC (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).im ≤ -(26 / 100)) := by
  have HD : 0 < Dts ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) := by simp [Dts]; norm_num
  have HB := (tail_le_S ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) 12 (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans (show _ ≤ (((7 / 100 : ℚ)) : ℝ) by norm_num)
  have h := ZetaSBounds.zetaS_bounds 80 28 60 40 60 8 5 8 (3 / 2) 2 12 (7 / 100) (68 / 100)
    (83 / 100) (-41 / 100) (-26 / 100) H0 H1 HD HB chkOff2
  push_cast at h
  refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-! ## Beyond Rocq: the repository's continued `ζ` -/

/-- `0.68 ≤ Re ζ(3/2 + 2i) ≤ 0.83`, `−0.41 ≤ Im ζ(3/2 + 2i) ≤ −0.26`,
`ζ = TDLean.Zeta.zetaCont`. -/
theorem zetaCont_3half_2_bounds :
    ((68 / 100 : ℝ) ≤ (TDLean.Zeta.zetaCont (3 / 2 + 2 * I)).re ∧
        (TDLean.Zeta.zetaCont (3 / 2 + 2 * I)).re ≤ 83 / 100) ∧
      (-(41 / 100 : ℝ) ≤ (TDLean.Zeta.zetaCont (3 / 2 + 2 * I)).im ∧
        (TDLean.Zeta.zetaCont (3 / 2 + 2 * I)).im ≤ -(26 / 100)) := by
  have H0 : 0 < (lineC ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)).re := by simp [lineC]
  have HD : 0 < Dts ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) := by simp [Dts]; norm_num
  have h := zeta_off_line_3half_2 H0 (ZetaSBounds.lineC_ne1 _ _ HD)
  rw [CZeta.zetaC_eq_zetaCont, ZetaLineS.lineC_eq] at h
  have e : ((((3 / 2 : ℚ) : ℝ) : ℂ) + (((2 : ℚ) : ℝ) : ℂ) * I) = 3 / 2 + 2 * I := by
    push_cast; ring
  rwa [e] at h

/-- `Im ζ(3/2 + 2i) < 0`. -/
theorem zetaCont_3half_2_im_neg : (TDLean.Zeta.zetaCont (3 / 2 + 2 * I)).im < 0 := by
  linarith [zetaCont_3half_2_bounds.2.2]

end TDLean.Spectral.ZetaCertOff2
