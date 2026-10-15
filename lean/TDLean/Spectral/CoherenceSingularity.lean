/-
  TDLean.Spectral.CoherenceSingularity

  ORACLE: spectral-theory/CoherenceSingularity.v

  WHAT THE ROCQ FILE PROVES. With `XiC` the Rocq completed zeta (`RiemannXiEntire.XiC`):
  `Re z = ½ → 1 − z̄ = z` (`line_fixed_of_half`); the conjugation law
  `XiC (1 − z̄) = conj (XiC z)` (`XiC_line_conj`, functional equation composed with Schwarz
  reflection); hence `Im (XiC z) = 0` on `Re z = ½` (`coherence_line`). With
  `Sbar z = 1 − z̄`: `Sbar z = z ↔ Re z = ½` (`Sbar_fixed_iff`). With `crit t = ½ + t i` and
  `xir t = Re (XiC (crit t))`: `Im (XiC (crit t)) = 0` (`XiC_crit_real`) and
  `XiC (crit t) = xir t` (`XiC_crit_eq`). `RH_XiC` (every zero of `XiC` has `Re z = ½`) is a
  definition only; `RH_is_coherence` and `RH_zeros_reach_R` restate it (every zero is fixed by
  `Sbar`; every zero equals `crit (Im z)`). All 9 Rocq results and 4 definitions are ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Sbar = TDLean.Zeta.refl` (`Sbar_eq_refl`), `= SpectralReflectionBridge.Sbar`.
  * `coherence_line` is `TDLean.FE.completedZeta_im_eq_zero` transported through
    `XiC = TDLean.FE.xi` (`coherence_line_xi`); `xir t = Re ξ(½ + it)` is Riemann's `Ξ(t)`
    (`xir_eq_xi`), continuous (`continuous_xir`), even (`xir_neg`), and `xir 0 > 0`
    (`xir_zero_pos`, from `TDLean.FE.completedZeta_half_re_lt_zero`).
  * `RH_XiC ↔ RiemannHypothesisXi.RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis`
    (`RH_XiC_iff`, `RH_XiC_iff_zeta`): equivalences of UNPROVED statements.

  FINDINGS. All true as stated, nothing vacuous. The "two spheres / coherence seam" wording is
  interpretation: the content is the conjugation law and the reality of `ξ` on `Re z = ½`.
  `RH_is_coherence` and `RH_zeros_reach_R` are restatements of RH, not progress on it; no zero
  of `XiC` is located by this file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroQuadruple
import TDLean.Spectral.SpectralReflectionBridge
import TDLean.FE.CriticalValue

namespace TDLean.Spectral.CoherenceSingularity

open Complex TDLean.Spectral.RiemannXiEntire

local notation "cj" => starRingEnd ℂ

/-- ORACLE: spectral-theory/CoherenceSingularity.v : line_fixed_of_half.
`Re z = ½ → 1 − z̄ = z`. -/
theorem line_fixed_of_half (z : ℂ) (hre : z.re = 2⁻¹) : 1 - cj z = z :=
  (ZetaZeroQuadruple.line_reflection_fixed_iff z).2 hre

/-- ORACLE: spectral-theory/CoherenceSingularity.v : XiC_line_conj.
`XiC (1 − z̄) = conj (XiC z)`. -/
theorem XiC_line_conj (z : ℂ) : XiC (1 - cj z) = cj (XiC z) := by
  rw [← XiC_symmetric (cj z)]; exact ZetaZeroQuadruple.XiC_conj z

/-- ORACLE: spectral-theory/CoherenceSingularity.v : coherence_line.
On `Re z = ½`, `XiC z` is real: `Im (XiC z) = 0`. -/
theorem coherence_line (z : ℂ) (hre : z.re = 2⁻¹) : (XiC z).im = 0 := by
  have h : XiC z = cj (XiC z) := by
    conv_lhs => rw [← line_fixed_of_half z hre]
    exact XiC_line_conj z
  have := congrArg Complex.im h
  rw [conj_im] at this
  linarith

/-- Cross-check with the repository: `coherence_line` via `XiC = ξ` and
`TDLean.FE.completedZeta_im_eq_zero`. -/
theorem coherence_line_xi {z : ℂ} (hre : z.re = 1 / 2) : (TDLean.FE.xi z).im = 0 := by
  rw [← XiC_eq_xi]; exact coherence_line z (by rw [hre]; norm_num)

/-- `Λ` is real on the critical line (`TDLean.FE.completedZeta_im_eq_zero`), the same
statement for the completed zeta itself. -/
theorem coherence_line_completedZeta {z : ℂ} (hre : z.re = 1 / 2) :
    (TDLean.FE.completedZeta z).im = 0 :=
  TDLean.FE.completedZeta_im_eq_zero hre

/-- ORACLE (definition): spectral-theory/CoherenceSingularity.v : Sbar.
The line reflection `z ↦ 1 − z̄`. -/
def Sbar (z : ℂ) : ℂ := 1 - cj z

/-- `Sbar` is the repository's reflection `TDLean.Zeta.refl`. -/
theorem Sbar_eq_refl : Sbar = TDLean.Zeta.refl := rfl

/-- `Sbar` is `SpectralReflectionBridge.Sbar`. -/
theorem Sbar_eq_bridge : Sbar = SpectralReflectionBridge.Sbar := rfl

/-- ORACLE: spectral-theory/CoherenceSingularity.v : Sbar_fixed_iff.
`Sbar z = z ↔ Re z = ½`. -/
theorem Sbar_fixed_iff (z : ℂ) : Sbar z = z ↔ z.re = 2⁻¹ :=
  ZetaZeroQuadruple.line_reflection_fixed_iff z

/-- ORACLE (definition): spectral-theory/CoherenceSingularity.v : RH_XiC.
Every zero of `XiC` has `Re z = ½`. A STATEMENT ONLY: it is not proved (RH is open). -/
def RH_XiC : Prop := ∀ z : ℂ, XiC z = 0 → z.re = 2⁻¹

/-- `RH_XiC` is `RiemannHypothesisXi.RiemannHypothesis` (same statement; neither proved). -/
theorem RH_XiC_iff : RH_XiC ↔ RiemannHypothesisXi.RiemannHypothesis := Iff.rfl

/-- `RH_XiC ↔ TDLean.Zeta.RiemannHypothesis` (equivalence of unproved statements). -/
theorem RH_XiC_iff_zeta : RH_XiC ↔ TDLean.Zeta.RiemannHypothesis :=
  RiemannHypothesisXi.RiemannHypothesis_iff

/-- ORACLE: spectral-theory/CoherenceSingularity.v : RH_is_coherence.
`RH_XiC ↔ ∀ z, XiC z = 0 → Sbar z = z`. A restatement, not progress on RH. -/
theorem RH_is_coherence : RH_XiC ↔ ∀ z : ℂ, XiC z = 0 → Sbar z = z := by
  simp only [RH_XiC, Sbar_fixed_iff]

/-- ORACLE (definition): spectral-theory/CoherenceSingularity.v : crit.
The critical line `t ↦ ½ + t i`. -/
noncomputable def crit (t : ℝ) : ℂ := ⟨2⁻¹, t⟩

/-- `crit t = ½ + t i`. -/
theorem crit_eq (t : ℝ) : crit t = 1 / 2 + t * I := by
  apply Complex.ext <;> simp [crit]

/-- ORACLE: spectral-theory/CoherenceSingularity.v : XiC_crit_real. -/
theorem XiC_crit_real (t : ℝ) : (XiC (crit t)).im = 0 := coherence_line _ rfl

/-- ORACLE (definition): spectral-theory/CoherenceSingularity.v : xir.
`xir t = Re (XiC (½ + t i))`. -/
noncomputable def xir (t : ℝ) : ℝ := (XiC (crit t)).re

/-- ORACLE: spectral-theory/CoherenceSingularity.v : XiC_crit_eq.
`XiC (crit t) = xir t` (as a real number). -/
theorem XiC_crit_eq (t : ℝ) : XiC (crit t) = (xir t : ℂ) := by
  apply Complex.ext
  · simp [xir]
  · simp [XiC_crit_real]

/-- `xir` is Riemann's `Ξ`: `xir t = Re ξ(½ + it)` with `ξ = TDLean.FE.xi`, and
`ξ(½ + it) = xir t`. -/
theorem xir_eq_xi (t : ℝ) : TDLean.FE.xi (1 / 2 + t * I) = (xir t : ℂ) := by
  rw [← XiC_eq_xi, ← crit_eq, XiC_crit_eq]

/-- `xir` is continuous. -/
theorem continuous_xir : Continuous xir := by
  have hc : Continuous crit := by
    have : crit = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := funext crit_eq
    rw [this]; fun_prop
  exact Complex.continuous_re.comp (differentiable_XiC.continuous.comp hc)

/-- `xir` is even: `Ξ(−t) = Ξ(t)`. -/
theorem xir_neg (t : ℝ) : xir (-t) = xir t := by
  have h : crit (-t) = 1 - crit t := by apply Complex.ext <;> simp [crit]; norm_num
  rw [xir, xir, h, ← XiC_symmetric]

/-- `xir 0 = Re ξ(½) > 0` (from `Λ(½) < 0`, `TDLean.FE.completedZeta_half_re_lt_zero`). -/
theorem xir_zero_pos : 0 < xir 0 := by
  have h0 : crit 0 = (1 / 2 : ℂ) := by apply Complex.ext <;> simp [crit]
  have hx : XiC (1 / 2) = -(1 / 8 : ℂ) * TDLean.FE.completedZeta (1 / 2) := by
    rw [XiC_eq_completedZeta (by norm_num) (by norm_num)]; ring
  have hl := TDLean.FE.completedZeta_half_re_lt_zero
  rw [xir, h0, hx]
  have : (-(1 / 8 : ℂ) * TDLean.FE.completedZeta (1 / 2)).re =
      -(1 / 8) * (TDLean.FE.completedZeta (1 / 2)).re := by
    simp [Complex.mul_re]
  rw [this]; linarith

/-- ORACLE: spectral-theory/CoherenceSingularity.v : RH_zeros_reach_R.
`RH_XiC ↔ ∀ z, XiC z = 0 → z = crit (Im z)`. A restatement, not progress on RH. -/
theorem RH_zeros_reach_R : RH_XiC ↔ ∀ z : ℂ, XiC z = 0 → z = crit z.im := by
  have key : ∀ z : ℂ, z = crit z.im ↔ z.re = 2⁻¹ := fun z => by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Complex.ext <;> simp [crit, h]
  simp only [RH_XiC, key]

end TDLean.Spectral.CoherenceSingularity
