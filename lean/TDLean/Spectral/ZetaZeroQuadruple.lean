/-
  TDLean.Spectral.ZetaZeroQuadruple

  ORACLE: spectral-theory/ZetaZeroQuadruple.v

  WHAT THE ROCQ FILE PROVES. Complex conjugation is a ring map fixing the reals
  (`Re_Cconj` … `Cconj_minus`); it commutes with `Cexpf` and `Cpw c` (`Cexpf_conj`,
  `Cpw_conj`), hence with the θ-tail kernel `wkerC` (`wkerC_conj`) and its integral `TC`
  (`TC_conj`), hence with the completed zeta `XiC` (`XiC_conj`). So `XiC z = 0 → XiC z̄ = 0`
  (`XiC_zero_conj`), and with `ZetaZeroPairing.XiC_zero_reflect` a zero `z` gives the zeros
  `z, 1 − z, z̄, 1 − z̄` (`XiC_zero_quadruple`). Finally `1 − z̄ = z → Re z = ½`
  (`line_reflection_fixed`). All 16 Rocq results are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `Cconj` is `starRingEnd ℂ`, `Cexpf` is `Complex.exp`
  (`CexpFull.Cexpf_eq`), `Cpw` is `CexpFull.Cpw` (`= (c : ℂ) ^ w` for `c > 0`), `TC` is the
  Lebesgue integral `ThetaTailEntire.TC`, `XiC` is `RiemannXiEntire.XiC` (`= TDLean.FE.xi`).
  `TC_conj` is `integral_conj` (Rocq: `improper_unique` on real and imaginary parts).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_conj` is `ZetaZeroPairing.XiC_conj` (already proved there via
    `TDLean.FE.mellinTail_conj`); `TC_conj` re-proves the tail half directly.
  * `line_reflection_fixed_iff`: `1 − z̄ = z ↔ Re z = ½` (`TDLean.Zeta.refl_fixed_iff`).
  * `RiemannHypothesis_iff_zeros_fixed`: `RiemannHypothesisXi.RiemannHypothesis` (every zero
    of `XiC` has `Re z = ½`) is equivalent to every zero being fixed by `z ↦ 1 − z̄`.

  FINDINGS. All true, axiom-clean, nothing vacuous. `line_reflection_fixed` mentions no zero;
  it is the one direction of an iff. The quadruple shows the zero set is symmetric about the
  critical line and the real axis; it locates no zero, and RH is neither proved nor reduced:
  `RiemannHypothesis_iff_zeros_fixed` is a restatement, not progress.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.RiemannHypothesisXi

namespace TDLean.Spectral.ZetaZeroQuadruple

open Complex MeasureTheory Set TDLean.Spectral.RiemannXiEntire TDLean.Spectral.ThetaTailEntire

local notation "cj" => starRingEnd ℂ

/-! ## 0. Conjugation is a ring homomorphism fixing the reals -/

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Re_Cconj. -/
theorem Re_Cconj (a : ℂ) : (cj a).re = a.re := conj_re a

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Im_Cconj. -/
theorem Im_Cconj (a : ℂ) : (cj a).im = -a.im := conj_im a

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cconj_RtoC. -/
theorem Cconj_RtoC (r : ℝ) : cj (r : ℂ) = r := conj_ofReal r

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cconj_C1. -/
theorem Cconj_C1 : cj 1 = 1 := map_one _

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cconj_C0. -/
theorem Cconj_C0 : cj 0 = 0 := map_zero _

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cconj_opp. -/
theorem Cconj_opp (a : ℂ) : cj (-a) = -cj a := map_neg _ a

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cconj_minus. -/
theorem Cconj_minus (a b : ℂ) : cj (a - b) = cj a - cj b := map_sub _ a b

/-! ## 1. The exponential and real-base powers commute with conjugation -/

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cexpf_conj. `conj (eʷ) = e^{w̄}`. -/
theorem Cexpf_conj (w : ℂ) : cj (CexpFull.Cexpf w) = CexpFull.Cexpf (cj w) := by
  rw [CexpFull.Cexpf_eq, CexpFull.Cexpf_eq, exp_conj]

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : Cpw_conj. Every real base `c` (Rocq's
`Cpw c w = exp (w ln c)`; it is `(c : ℂ) ^ w` for `c > 0`, `cpow_conj_ofReal`). -/
theorem Cpw_conj (c : ℝ) (w : ℂ) : cj (CexpFull.Cpw c w) = CexpFull.Cpw c (cj w) := by
  rw [CexpFull.Cpw, CexpFull.Cpw, Cexpf_conj, map_mul, Cconj_RtoC]

/-- `conj (c ^ w) = c ^ w̄` for a real base `c > 0` (mathlib `cpow`). -/
theorem cpow_conj_ofReal {c : ℝ} (hc : 0 < c) (w : ℂ) :
    cj ((c : ℂ) ^ w) = (c : ℂ) ^ (cj w) := by
  rw [← CexpFull.Cpw_eq_cpow hc, ← CexpFull.Cpw_eq_cpow hc, Cpw_conj]

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : wkerC_conj.
The θ-tail integrand is conjugate-symmetric: `wkerC z̄ u = conj (wkerC z u)`. -/
theorem wkerC_conj (z : ℂ) (u : ℝ) : wkerC (cj z) u = cj (wkerC z u) := by
  rw [wkerC, wkerC, map_mul, Cconj_RtoC, cpow_conj_ofReal (MellinElem.clamp_pos u)]
  simp [map_sub, map_div₀, map_ofNat]

/-! ## 2. `TC` commutes with conjugation -/

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : TC_conj. `TC z̄ = conj (TC z)`. -/
theorem TC_conj (z : ℂ) : TC (cj z) = cj (TC z) := by
  rw [TC, TC]
  simp_rw [wkerC_conj]
  exact integral_conj

/-- Cross-check: `TC_conj` agrees with the repository's `TDLean.FE.mellinTail_conj` route
(`TC z = mellinTail (z/2 − 1)`). -/
theorem TC_conj_eq_mellinTail (z : ℂ) :
    TC (cj z) = TDLean.FE.mellinTail (cj z / 2 - 1) := TC_eq_mellinTail _

/-! ## 3. `XiC` is real -/

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : one_minus_conj.
`conj (−1·z + 1) = −1·z̄ + 1`. -/
theorem one_minus_conj (z : ℂ) : cj (-1 * z + 1) = -1 * cj z + 1 := by
  simp [map_add, map_neg, map_one]

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : XiC_conj. `XiC z̄ = conj (XiC z)`.
Proved here from `TC_conj` and `XiC_eq` (also `ZetaZeroPairing.XiC_conj`). -/
theorem XiC_conj (z : ℂ) : XiC (cj z) = cj (XiC z) := by
  rw [XiC_eq, XiC_eq]
  have h1 : (1 : ℂ) - cj z = cj (1 - z) := by simp
  rw [h1, TC_conj, TC_conj]
  simp [map_add, map_mul, map_sub, map_ofNat]

/-! ## 4. The conjugate reflection of zeros, and the quadruple -/

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : XiC_zero_conj. -/
theorem XiC_zero_conj (z : ℂ) (hz : XiC z = 0) : XiC (cj z) = 0 := by
  rw [XiC_conj, hz, Cconj_C0]

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : XiC_zero_quadruple.
`XiC z = 0` gives `XiC` zero at `z, 1 − z, z̄, 1 − z̄`. -/
theorem XiC_zero_quadruple (z : ℂ) (hz : XiC z = 0) :
    XiC z = 0 ∧ XiC (1 - z) = 0 ∧ XiC (cj z) = 0 ∧ XiC (1 - cj z) = 0 :=
  ⟨hz, ZetaZeroPairing.XiC_zero_reflect z hz, XiC_zero_conj z hz,
    ZetaZeroPairing.XiC_zero_reflect _ (XiC_zero_conj z hz)⟩

/-- ORACLE: spectral-theory/ZetaZeroQuadruple.v : line_reflection_fixed.
`1 − z̄ = z → Re z = ½` (any `z`; no zero involved). Iff: `line_reflection_fixed_iff`. -/
theorem line_reflection_fixed (z : ℂ) (h : 1 - cj z = z) : z.re = 2⁻¹ := by
  have h' := congrArg Complex.re h
  simp only [sub_re, one_re, conj_re] at h'
  linarith

/-- The fixed set of `z ↦ 1 − z̄` is exactly the line `Re z = ½`. -/
theorem line_reflection_fixed_iff (z : ℂ) : 1 - cj z = z ↔ z.re = 2⁻¹ := by
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  exact TDLean.Zeta.refl_fixed_iff z

/-- `RiemannHypothesisXi.RiemannHypothesis` (all zeros of `XiC` on `Re z = ½`, UNPROVED) is
equivalent to: every zero of `XiC` is fixed by `z ↦ 1 − z̄`. A restatement only. -/
theorem RiemannHypothesis_iff_zeros_fixed :
    RiemannHypothesisXi.RiemannHypothesis ↔ ∀ z : ℂ, XiC z = 0 → 1 - cj z = z := by
  unfold RiemannHypothesisXi.RiemannHypothesis
  simp only [line_reflection_fixed_iff]

end TDLean.Spectral.ZetaZeroQuadruple
