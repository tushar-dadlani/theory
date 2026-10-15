/-
  TDLean.Spectral.ZetaCriticalLine

  ORACLE: spectral-theory/ZetaCriticalLine.v

  WHAT THE ROCQ FILE PROVES. On the line `Re z = ½` the two reflections agree, `1 − z = z̄`
  (`line_one_minus_eq_conj`); with `XiC z = XiC (1 − z)` (`RiemannXiEntire.XiC_symmetric`) and
  `XiC z̄ = conj (XiC z)` (`ZetaZeroQuadruple.XiC_conj`) this gives `Im (XiC z) = 0` on the
  line (`XiC_real_on_line`). Both Rocq results are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `line_one_minus_eq_conj_iff`: `1 − z = z̄ ↔ Re z = ½` (the exact form).
  * `XiC_real_on_line` is `TDLean.FE.xi_im_eq_zero` through `XiC = TDLean.FE.xi`.
  * `XiC_on_line_eq_Zline`: `XiC (½ + it) = Z(t)` with the repository's real function
    `TDLean.FE.Zline` (`FE.xi_critical_formula`); `XiC_half_pos`: `XiC ½ = Z(0) > 0`.

  FINDINGS. True, unconditional, nothing vacuous. The name and header are accurate: the
  content is that `ξ` is REAL on the critical line. It locates no zero of `ζ` on or off the
  line; RH is neither proved nor reduced. The header's "basis of zero counting and numerical
  verification" is interpretation: no counting or sign-change argument appears.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroQuadruple
import TDLean.FE.CriticalFormula

namespace TDLean.Spectral.ZetaCriticalLine

open Complex TDLean.Spectral.RiemannXiEntire

/-- ORACLE: spectral-theory/ZetaCriticalLine.v : line_one_minus_eq_conj.
On `Re z = ½`, `1 − z = z̄`. -/
theorem line_one_minus_eq_conj (z : ℂ) (Hz : z.re = 2⁻¹) : 1 - z = (starRingEnd ℂ) z := by
  apply Complex.ext <;> simp [Hz]; norm_num

/-- Exact form: `1 − z = z̄ ↔ Re z = ½`. -/
theorem line_one_minus_eq_conj_iff (z : ℂ) : 1 - z = (starRingEnd ℂ) z ↔ z.re = 2⁻¹ := by
  refine ⟨fun h => ?_, line_one_minus_eq_conj z⟩
  have h' := congrArg Complex.re h
  simp only [sub_re, one_re, conj_re] at h'
  linarith

/-- ORACLE: spectral-theory/ZetaCriticalLine.v : XiC_real_on_line.
`XiC` (the completed zeta `ξ`) is real on the critical line: `Im (XiC z) = 0` if `Re z = ½`. -/
theorem XiC_real_on_line (z : ℂ) (Hz : z.re = 2⁻¹) : (XiC z).im = 0 := by
  have Hfix : XiC z = (starRingEnd ℂ) (XiC z) := by
    calc XiC z = XiC (1 - z) := XiC_symmetric z
      _ = XiC ((starRingEnd ℂ) z) := by rw [line_one_minus_eq_conj z Hz]
      _ = (starRingEnd ℂ) (XiC z) := ZetaZeroQuadruple.XiC_conj z
  have HIm := congrArg Complex.im Hfix
  rw [conj_im] at HIm
  linarith

/-- Cross-check with the repository's `TDLean.FE.xi_im_eq_zero`. -/
theorem XiC_real_on_line_FE (z : ℂ) (Hz : z.re = 1 / 2) : (XiC z).im = 0 := by
  rw [XiC_eq_xi]; exact TDLean.FE.xi_im_eq_zero Hz

/-- On the line, `XiC (½ + it)` is the real number `Z(t)` (`TDLean.FE.Zline`). -/
theorem XiC_on_line_eq_Zline (t : ℝ) :
    XiC (1 / 2 + (t : ℂ) * I) = ((TDLean.FE.Zline t : ℝ) : ℂ) := by
  rw [XiC_eq_xi]; exact TDLean.FE.xi_critical_formula t

/-- `XiC ½ = Z(0) > 0`: the centre of the critical line is not a zero. -/
theorem XiC_half_pos : 0 < (XiC (1 / 2 : ℂ)).re := by
  rw [XiC_eq_xi]; exact TDLean.FE.xi_half_re_pos

end TDLean.Spectral.ZetaCriticalLine
