/-
  TDLean.Spectral.ZetaCertHalf2

  ORACLE: spectral-theory/ZetaCertHalf2.v

  WHAT THE ROCQ FILE PROVES.
  * `IzetaS_matches_Izeta2`: at `σ = 1/2`, `t = 2`, `M = 12`, tail `4/100`, the `σ`-general
    evaluator `ZetaEncloseS.IzetaS` returns exactly what the critical-line evaluator
    `ZetaEnclose.Izeta2` returns (Rocq: `vm_compute`).
  * `chkH2`: the evaluator's verdict (a `Bool`) that its intervals lie in
    `[0.40, 0.49] × [−0.36, −0.27]`.
  * `zeta_half_2`: hence `0.40 ≤ Re ζ(½ + 2i) ≤ 0.49` and `−0.36 ≤ Im ζ(½ + 2i) ≤ −0.27`
    (Rocq's `zetaC`, through `ZetaSBounds.zetaS_bounds` and `ZetaEncloseS.tail_le_S`).
  All 3 Rocq results are ported with their names.

  METHOD. `chkH2` is `decide +kernel` (no `native_decide`): Lean's kernel evaluates `IzetaS`
  at `M = 12` directly. `IzetaS_matches_Izeta2` is not computed at all: it is the instance
  of a general identity (below).

  BEYOND ROCQ.
  * `IzetaS_half`: `IzetaS … (1/2) t M B = Izeta2 … t M B` for **every** parameter list,
    ordinate, truncation and tail, from `uqs (1/2) t = uq t`, `vqs (1/2) t = vq t`
    (`uqs_half`, `vqs_half`), `IquadS … (1/2) = Iquad'` (`IquadS_half`) and induction on the
    sum (`ISum2S_half`). Lean's `ℚ` is normalised, so this is an equality of values, and it
    holds for all inputs, not one.
  * `zetaCont_half_2_bounds`: the same enclosure for the repository's continued
    `ζ = TDLean.Zeta.zetaCont` at `½ + 2i`; in particular `ζ(½ + 2i) ≠ 0`
    (`zetaCont_half_2_ne_zero`), kernel-checked.

  FINDINGS. All true, none vacuous. The Rocq header's "strongest available check that all six
  σ sites were generalised correctly" is weaker than what holds: the two evaluators agree
  identically at `σ = ½` (`IzetaS_half`), so the equality is a consequence of the definitions,
  not a regression test that could detect anything at other `σ`. Nothing about zeros is
  claimed in Rocq. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CZeta
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.FirstZeroBridge
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.ZetaEnclose
import TDLean.Spectral.ZetaLineS
import TDLean.Spectral.ZetaEncloseS
import TDLean.Spectral.ZetaSBounds

namespace TDLean.Spectral.ZetaCertHalf2

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.ZetaLineS (lineC Dts)
open TDLean.Spectral.ZetaEnclose (uq vq Iquad' ISum2 Izeta2)
open TDLean.Spectral.ZetaEncloseS (Dq uqs vqs IquadS ISum2S IzetaS tail_le_S)

/-! ## The two evaluators agree identically at `σ = ½` (beyond Rocq) -/

/-- `uqs (1/2) t = uq t`. -/
theorem uqs_half (tq : ℚ) : uqs (1 / 2) tq = uq tq := by
  simp only [uqs, uq, Dq]; norm_num

/-- `vqs (1/2) t = vq t`. -/
theorem vqs_half (tq : ℚ) : vqs (1 / 2) tq = vq tq := by
  simp only [vqs, vq, Dq]; norm_num

/-- `IquadS` at `σ = ½` is `Iquad'`. -/
theorem IquadS_half (p m pr pc mc nc : ℕ) (tq : ℚ) (L : Itv) :
    IquadS p m pr pc mc nc (1 / 2) tq L = Iquad' p m pr pc mc nc tq L := by
  simp only [IquadS, Iquad', uqs_half, vqs_half]
  norm_num
  rfl

/-- `ISum2S` at `σ = ½` is `ISum2`, for every truncation. -/
theorem ISum2S_half (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) :
    ISum2S p m pl pr pc mc nc K (1 / 2) tq M = ISum2 p m pl pr pc mc nc K tq M := by
  induction M with
  | zero => simp only [ISum2S, ISum2, IquadS_half]; rfl
  | succ k ih => simp only [ISum2S, ISum2, IquadS_half, ih]; rfl

/-- **`IzetaS` at `σ = ½` is `Izeta2`**, for all parameters, ordinates, truncations, tails. -/
theorem IzetaS_half (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ) :
    IzetaS p m pl pr pc mc nc K (1 / 2) tq M Bq = Izeta2 p m pl pr pc mc nc K tq M Bq := by
  simp only [IzetaS, Izeta2, ISum2S_half, uqs_half, vqs_half]; rfl

/-- ORACLE: spectral-theory/ZetaCertHalf2.v : IzetaS_matches_Izeta2.
The instance `t = 2`, `M = 12`, tail `4/100` of `IzetaS_half`. -/
theorem IzetaS_matches_Izeta2 :
    IzetaS 80 28 60 40 60 8 5 8 (1 / 2) 2 12 (4 / 100)
      = Izeta2 80 28 60 40 60 8 5 8 2 12 (4 / 100) :=
  IzetaS_half _ _ _ _ _ _ _ _ _ _ _

/-! ## The enclosure -/

/-- ORACLE: spectral-theory/ZetaCertHalf2.v : chkH2.
The evaluator's verdict at `½ + 2i`, `M = 12`, tail `4/100` (`decide +kernel`). -/
theorem chkH2 :
    (match IzetaS 80 28 60 40 60 8 5 8 (1 / 2) 2 12 (4 / 100) with
      | some (zr, zi) =>
          (decide ((40 / 100 : ℚ) ≤ zr.ilo) && decide (zr.ihi ≤ (49 / 100 : ℚ))) &&
            (decide ((-36 / 100 : ℚ) ≤ zi.ilo) && decide (zi.ihi ≤ (-27 / 100 : ℚ)))
      | none => false) = true := by
  decide +kernel

/-- ORACLE: spectral-theory/ZetaCertHalf2.v : zeta_half_2.
`0.40 ≤ Re ζ(½ + 2i) ≤ 0.49`, `−0.36 ≤ Im ζ(½ + 2i) ≤ −0.27` (Rocq's `zetaC`). -/
theorem zeta_half_2 (H0 : 0 < (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)).re)
    (H1 : 1 - lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) ≠ 0) :
    ((40 / 100 : ℝ) ≤ (zetaC (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).re ∧
        (zetaC (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).re ≤ 49 / 100) ∧
      (-(36 / 100 : ℝ) ≤ (zetaC (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).im ∧
        (zetaC (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) H0 H1).im ≤ -(27 / 100)) := by
  have HD : 0 < Dts ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) := by simp [Dts]; norm_num
  have HB := (tail_le_S ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) 12 (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans (show _ ≤ (((4 / 100 : ℚ)) : ℝ) by norm_num)
  have h := ZetaSBounds.zetaS_bounds 80 28 60 40 60 8 5 8 (1 / 2) 2 12 (4 / 100) (40 / 100)
    (49 / 100) (-36 / 100) (-27 / 100) H0 H1 HD HB chkH2
  push_cast at h
  refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-! ## Beyond Rocq: the repository's continued `ζ` -/

/-- `0.40 ≤ Re ζ(½ + 2i) ≤ 0.49`, `−0.36 ≤ Im ζ(½ + 2i) ≤ −0.27`, `ζ = TDLean.Zeta.zetaCont`. -/
theorem zetaCont_half_2_bounds :
    ((40 / 100 : ℝ) ≤ (TDLean.Zeta.zetaCont (1 / 2 + 2 * I)).re ∧
        (TDLean.Zeta.zetaCont (1 / 2 + 2 * I)).re ≤ 49 / 100) ∧
      (-(36 / 100 : ℝ) ≤ (TDLean.Zeta.zetaCont (1 / 2 + 2 * I)).im ∧
        (TDLean.Zeta.zetaCont (1 / 2 + 2 * I)).im ≤ -(27 / 100)) := by
  have H0 : 0 < (lineC ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ)).re := by simp [lineC]
  have HD : 0 < Dts ((1 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) := by simp [Dts]; norm_num
  have h := zeta_half_2 H0 (ZetaSBounds.lineC_ne1 _ _ HD)
  rw [CZeta.zetaC_eq_zetaCont, ZetaLineS.lineC_eq] at h
  have e : ((((1 / 2 : ℚ) : ℝ) : ℂ) + (((2 : ℚ) : ℝ) : ℂ) * I) = 1 / 2 + 2 * I := by
    push_cast; ring
  rwa [e] at h

/-- `ζ(½ + 2i) ≠ 0` (kernel-checked: `Re ζ(½ + 2i) ≥ 0.40`). -/
theorem zetaCont_half_2_ne_zero : TDLean.Zeta.zetaCont (1 / 2 + 2 * I) ≠ 0 := by
  intro h
  have := zetaCont_half_2_bounds.1.1
  rw [h, Complex.zero_re] at this
  norm_num at this

end TDLean.Spectral.ZetaCertHalf2
