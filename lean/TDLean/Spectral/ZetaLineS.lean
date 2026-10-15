/-
  TDLean.Spectral.ZetaLineS

  ORACLE: spectral-theory/ZetaLineS.v

  WHAT THE ROCQ FILE PROVES. With `lineC σ t = σ + t i`, `Dts σ t = (1 − σ)² + t²`,
  `gC s x = x^{−s}` and `GC s x = x^{1−s}/(1 − s)` (`CZetaTerm`), and Rocq's `ln`:
  * `0 < Dts σ t ↔ σ ≠ 1 ∨ t ≠ 0` (`Dts_pos_iff`), `Dts ½ t = ¼ + t²`, `lineC ½ = crit`;
  * `Re gC = e^{−σ ln x} cos(t ln x)`, `Im gC = −e^{−σ ln x} sin(t ln x)`
    (`Re_gC_line`, `Im_gC_line`);
  * for `Dts σ t > 0`: `Re GC = e^{(1−σ) ln x}(cos · (1−σ)/D + sin · t/D)` and
    `Im GC = e^{(1−σ) ln x}(cos · t/D − sin · (1−σ)/D)` (`Re_GC_line`, `Im_GC_line`);
  * `Re (s − 1)⁻¹ = −(1−σ)/D`, `Im (s − 1)⁻¹ = −t/D` (`Re_Cinv_line`, `Im_Cinv_line`);
  * agreement with the critical line (`Re_gC_line_crit`, `Re_Cinv_line_crit`).
  All 11 Rocq results and the definitions `lineC`, `Dts` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `lineC_eq`: `lineC σ t = σ + t i`; `Dts_eq_normSq`: `Dts σ t = |s − 1|²` (mathlib
    `Complex.normSq`); `Dts_pos_iff_ne_one`: `0 < Dts σ t ↔ lineC σ t ≠ 1`.
  * `gC_line_eq_cpow`: for `x > 0`, `gC (σ + t i) x = (x : ℂ)^{−(σ + t i)}`, and there Rocq's
    `ln` is `Real.log`.

  FINDINGS. All true as stated; the header's sign warning (b) is correct
  (`Re (s−1)⁻¹ = −(1−σ)/D` while `GC` carries `+(1−σ)/D`). The hypothesis `0 < Dts σ t` is
  only needed for Rocq's unspecified `/0`: with Lean's (and Rocq's `Cinv`) convention
  `0⁻¹ = 0` all four results hold for every `σ, t` (`Re_GC_line'`, `Im_GC_line'`,
  `Re_Cinv_line'`, `Im_Cinv_line'`), since at `s = 1` both sides are `0`. Nothing here is
  about ζ's zeros. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CPowBase
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CoherenceSingularity

namespace TDLean.Spectral.ZetaLineS

open Complex
open TDLean.Spectral.CoqReals (ln ln_of_pos Rpower)
open TDLean.Spectral.CZetaTerm (gC GC)
open TDLean.Spectral.CoherenceSingularity (crit)

/-- ORACLE (definition): spectral-theory/ZetaLineS.v : lineC. `σ + t i`. -/
def lineC (sg t : ℝ) : ℂ := ⟨sg, t⟩

/-- ORACLE (definition): spectral-theory/ZetaLineS.v : Dts. `(1 − σ)² + t²`. -/
def Dts (sg t : ℝ) : ℝ := (1 - sg) ^ 2 + t ^ 2

/-- `lineC σ t = σ + t i`. -/
theorem lineC_eq (sg t : ℝ) : lineC sg t = sg + t * I := by
  apply Complex.ext <;> simp [lineC]

/-- `Dts σ t = |s − 1|²` (mathlib `normSq`). -/
theorem Dts_eq_normSq (sg t : ℝ) : Dts sg t = normSq (lineC sg t - 1) := by
  rw [Dts, normSq_apply]; simp [lineC]; ring

/-- ORACLE: spectral-theory/ZetaLineS.v : Dts_pos_iff.
`0 < Dts σ t ↔ σ ≠ 1 ∨ t ≠ 0`. -/
theorem Dts_pos_iff (sg t : ℝ) : 0 < Dts sg t ↔ (sg ≠ 1 ∨ t ≠ 0) := by
  unfold Dts
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    rw [hc.1, hc.2] at h; norm_num at h
  · rintro (h | h)
    · have h1 : (1 - sg) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm h))
      have h2 := lt_of_le_of_ne (sq_nonneg (1 - sg)) (Ne.symm h1)
      nlinarith [sq_nonneg t]
    · have h1 : t ^ 2 ≠ 0 := pow_ne_zero 2 h
      have h2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm h1)
      nlinarith [sq_nonneg (1 - sg)]

/-- `0 < Dts σ t ↔ lineC σ t ≠ 1`: `D` vanishes exactly at `s = 1`. -/
theorem Dts_pos_iff_ne_one (sg t : ℝ) : 0 < Dts sg t ↔ lineC sg t ≠ 1 := by
  rw [Dts_eq_normSq, normSq_pos, sub_ne_zero]

/-- ORACLE: spectral-theory/ZetaLineS.v : Dts_crit. `Dts ½ t = ¼ + t²`. -/
theorem Dts_crit (t : ℝ) : Dts 2⁻¹ t = 4⁻¹ + t ^ 2 := by
  unfold Dts; ring

/-- ORACLE: spectral-theory/ZetaLineS.v : lineC_crit. `lineC ½ t = crit t`. -/
theorem lineC_crit (t : ℝ) : lineC 2⁻¹ t = crit t := rfl

/-! ## `g(x) = x^{−s}` -/

/-- ORACLE: spectral-theory/ZetaLineS.v : Re_gC_line.
`Re x^{−s} = e^{−σ ln x} cos(t ln x)` (every real `x`, Rocq's `ln`). -/
theorem Re_gC_line (sg t x : ℝ) :
    (gC (lineC sg t) x).re = Real.exp (-sg * ln x) * Real.cos (t * ln x) := by
  rw [gC, CPowBase.Re_Cpw]
  simp [lineC, Rpower, neg_mul, Real.cos_neg]

/-- ORACLE: spectral-theory/ZetaLineS.v : Im_gC_line.
`Im x^{−s} = −e^{−σ ln x} sin(t ln x)`. -/
theorem Im_gC_line (sg t x : ℝ) :
    (gC (lineC sg t) x).im = -(Real.exp (-sg * ln x) * Real.sin (t * ln x)) := by
  rw [gC, CPowBase.Im_Cpw]
  simp [lineC, Rpower, neg_mul, Real.sin_neg]

/-- For `x > 0`, `gC (σ + t i) x = (x : ℂ)^{−(σ + t i)}` (mathlib `cpow`). -/
theorem gC_line_eq_cpow (sg t : ℝ) {x : ℝ} (hx : 0 < x) :
    gC (lineC sg t) x = (x : ℂ) ^ (-(sg + t * I)) := by
  rw [gC, CexpFull.Cpw_eq_cpow hx, lineC_eq]

/-! ## `G(x) = x^{1−s}/(1−s)`; hypothesis-free forms first -/

/-- `Re GC` on `Re s = σ`, with no hypothesis (`0⁻¹ = 0`). -/
theorem Re_GC_line' (sg t x : ℝ) :
    (GC (lineC sg t) x).re = Real.exp ((1 - sg) * ln x) *
      (Real.cos (t * ln x) * ((1 - sg) / Dts sg t) + Real.sin (t * ln x) * (t / Dts sg t)) := by
  rw [GC, mul_re, CPowBase.Re_Cpw, CPowBase.Im_Cpw, inv_re, inv_im, normSq_apply]
  simp [lineC, Rpower, Dts, Real.cos_neg, Real.sin_neg]
  ring

/-- `Im GC` on `Re s = σ`, with no hypothesis (`0⁻¹ = 0`). -/
theorem Im_GC_line' (sg t x : ℝ) :
    (GC (lineC sg t) x).im = Real.exp ((1 - sg) * ln x) *
      (Real.cos (t * ln x) * (t / Dts sg t) - Real.sin (t * ln x) * ((1 - sg) / Dts sg t)) := by
  rw [GC, mul_im, CPowBase.Re_Cpw, CPowBase.Im_Cpw, inv_re, inv_im, normSq_apply]
  simp [lineC, Rpower, Dts, Real.cos_neg, Real.sin_neg]
  ring

/-- ORACLE: spectral-theory/ZetaLineS.v : Re_GC_line.
For `D > 0`: `Re GC = e^{(1−σ) ln x}(cos(t ln x)(1−σ)/D + sin(t ln x) t/D)`. -/
theorem Re_GC_line (sg t x : ℝ) (_HD : 0 < Dts sg t) :
    (GC (lineC sg t) x).re = Real.exp ((1 - sg) * ln x) *
      (Real.cos (t * ln x) * ((1 - sg) / Dts sg t) + Real.sin (t * ln x) * (t / Dts sg t)) :=
  Re_GC_line' sg t x

/-- ORACLE: spectral-theory/ZetaLineS.v : Im_GC_line.
For `D > 0`: `Im GC = e^{(1−σ) ln x}(cos(t ln x) t/D − sin(t ln x)(1−σ)/D)`. -/
theorem Im_GC_line (sg t x : ℝ) (_HD : 0 < Dts sg t) :
    (GC (lineC sg t) x).im = Real.exp ((1 - sg) * ln x) *
      (Real.cos (t * ln x) * (t / Dts sg t) - Real.sin (t * ln x) * ((1 - sg) / Dts sg t)) :=
  Im_GC_line' sg t x

/-! ## The head term `1/(s − 1)` -/

/-- `Re (s − 1)⁻¹ = −(1−σ)/D`, with no hypothesis. -/
theorem Re_Cinv_line' (sg t : ℝ) : (lineC sg t - 1)⁻¹.re = -((1 - sg) / Dts sg t) := by
  rw [inv_re, normSq_apply]; simp [lineC, Dts]; ring

/-- `Im (s − 1)⁻¹ = −t/D`, with no hypothesis. -/
theorem Im_Cinv_line' (sg t : ℝ) : (lineC sg t - 1)⁻¹.im = -(t / Dts sg t) := by
  rw [inv_im, normSq_apply]; simp [lineC, Dts]; ring

/-- ORACLE: spectral-theory/ZetaLineS.v : Re_Cinv_line.
For `D > 0`: `Re (s − 1)⁻¹ = −(1−σ)/D` (note the sign). -/
theorem Re_Cinv_line (sg t : ℝ) (_HD : 0 < Dts sg t) :
    (lineC sg t - 1)⁻¹.re = -((1 - sg) / Dts sg t) := Re_Cinv_line' sg t

/-- ORACLE: spectral-theory/ZetaLineS.v : Im_Cinv_line.
For `D > 0`: `Im (s − 1)⁻¹ = −t/D`. -/
theorem Im_Cinv_line (sg t : ℝ) (_HD : 0 < Dts sg t) :
    (lineC sg t - 1)⁻¹.im = -(t / Dts sg t) := Im_Cinv_line' sg t

/-! ## Agreement with the critical line -/

/-- ORACLE: spectral-theory/ZetaLineS.v : Re_gC_line_crit. -/
theorem Re_gC_line_crit (t x : ℝ) : (gC (lineC 2⁻¹ t) x).re = (gC (crit t) x).re := by
  rw [lineC_crit]

/-- ORACLE: spectral-theory/ZetaLineS.v : Re_Cinv_line_crit.
`Re (crit t − 1)⁻¹ = −(½)/(¼ + t²)`. -/
theorem Re_Cinv_line_crit (t : ℝ) : (lineC 2⁻¹ t - 1)⁻¹.re = -(2⁻¹ / (4⁻¹ + t ^ 2)) := by
  rw [Re_Cinv_line', Dts_crit]; norm_num

end TDLean.Spectral.ZetaLineS
