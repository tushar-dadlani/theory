/-
  TDLean.Spectral.CriticalLine

  ORACLE: spectral-theory/CriticalLine.v

  WHAT THE ROCQ FILE PROVES. One theorem and two arithmetic facts: `EtaZetaStrip`'s real
  identity specialised to the single real point `s = 1/2` of the critical line,
  `eta_at_half : eta_partial (1/2) M → (1 − √2)·zeta_cont (1/2)` (the even-cutoff partial sums
  of `Σ (−1)^{n−1} n^{−1/2}`), plus `half_pos : 0 < 1/2`, `half_ne1 : 1/2 ≠ 1`. All three are
  ported with their names.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)`; `zeta_cont (/2) half_pos half_ne1`
  is `Ell2ZetaCont.zeta_cont 2⁻¹` (no proof arguments); `sqrt` is `Real.sqrt`;
  `eta_partial` is `ZeroAsLimit.eta_partial`.

  REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `eta_at_half_zetaCont`: the limit is `(1 − √2)·ζ(1/2)`, `ζ = TDLean.Zeta.zetaCont`
    (real at `1/2`, `zetaCont_half_eq`).
  * `half_mem_criticalLine`, `criticalLine_real_iff`: `1/2 ∈ TDLean.Zeta.criticalLine`, and it
    is the only real point of that line.
  * `zeta_cont_half_neg`, `zetaCont_half_ne_zero`: `ζ(1/2) < 0`, so `ζ(1/2) ≠ 0`, and the limit
    of `eta_at_half` is strictly positive (`eta_at_half_limit_pos`).
  * `zetaCont_ne_zero_of_mem_criticalLine_real`: `ζ` has no zero at the real point of the
    critical line.

  FINDINGS. True as stated. The header's claim "ζ(1/2) ≠ 0" is not proved in the Rocq file
  (it cites the location of the first zero); it is proved here (`zetaCont_half_ne_zero`, from
  `EtaZetaStrip.zeta_cont_neg`). The file says nothing about any non-real point of the critical
  line, hence nothing about the nontrivial zeros or the Riemann hypothesis; the complex eta
  identity it describes as the "honest horizon" is not stated. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.ZeroAsLimit
import TDLean.Spectral.EtaZetaStrip
import TDLean.Zeta.CriticalLine

namespace TDLean.Spectral.CriticalLine

open Filter Topology TDLean.Spectral.Ell2ZetaCont TDLean.Spectral.ZeroAsLimit

/-- ORACLE: spectral-theory/CriticalLine.v : half_pos. -/
theorem half_pos : (0 : ℝ) < 2⁻¹ := by norm_num

/-- ORACLE: spectral-theory/CriticalLine.v : half_ne1. -/
theorem half_ne1 : (2 : ℝ)⁻¹ ≠ 1 := by norm_num

/-- `2^{1 − 1/2} = √2`. -/
theorem two_rpow_half : (2 : ℝ) ^ (1 - (2 : ℝ)⁻¹) = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]; norm_num

/-- ORACLE: spectral-theory/CriticalLine.v : eta_at_half.
The even-cutoff alternating sums at `s = 1/2` tend to `(1 − √2)·zeta_cont (1/2)`. -/
theorem eta_at_half :
    Tendsto (eta_partial 2⁻¹) atTop (𝓝 ((1 - Real.sqrt 2) * zeta_cont 2⁻¹)) := by
  have H := EtaZetaStrip.eta_zeta_cont_strip 2⁻¹ half_pos half_ne1
  rwa [two_rpow_half] at H

/-! ## Beyond Rocq: the repository's `ζ`, and the real point of the critical line -/

/-- `ζ(1/2)` (`TDLean.Zeta.zetaCont`) is the real number `zeta_cont (1/2)`. -/
theorem zetaCont_half_eq :
    TDLean.Zeta.zetaCont ((2⁻¹ : ℝ) : ℂ) = (zeta_cont 2⁻¹ : ℂ) :=
  zeta_cont_eq_zetaCont 2⁻¹ half_ne1

/-- `eta_at_half` with the limit `(1 − √2)·Re ζ(1/2)`, `ζ = TDLean.Zeta.zetaCont`. -/
theorem eta_at_half_zetaCont :
    Tendsto (eta_partial 2⁻¹) atTop
      (𝓝 ((1 - Real.sqrt 2) * (TDLean.Zeta.zetaCont ((2⁻¹ : ℝ) : ℂ)).re)) := by
  rw [zetaCont_half_eq, Complex.ofReal_re]
  exact eta_at_half

/-- `1/2` lies on `TDLean.Zeta.criticalLine`. -/
theorem half_mem_criticalLine : ((2⁻¹ : ℝ) : ℂ) ∈ TDLean.Zeta.criticalLine := by
  simp [TDLean.Zeta.criticalLine]

/-- A real point lies on the critical line iff it is `1/2`. -/
theorem criticalLine_real_iff (x : ℝ) : (x : ℂ) ∈ TDLean.Zeta.criticalLine ↔ x = 2⁻¹ := by
  simp [TDLean.Zeta.criticalLine]

/-- `zeta_cont (1/2) < 0`. -/
theorem zeta_cont_half_neg : zeta_cont 2⁻¹ < 0 :=
  EtaZetaStrip.zeta_cont_neg half_pos (by norm_num)

/-- `ζ(1/2) ≠ 0` (`ζ = TDLean.Zeta.zetaCont`). -/
theorem zetaCont_half_ne_zero : TDLean.Zeta.zetaCont ((2⁻¹ : ℝ) : ℂ) ≠ 0 :=
  EtaZetaStrip.zetaCont_ofReal_ne_zero half_pos (by norm_num)

/-- The limit in `eta_at_half` is strictly positive (`1 − √2 < 0`, `zeta_cont (1/2) < 0`). -/
theorem eta_at_half_limit_pos : 0 < (1 - Real.sqrt 2) * zeta_cont 2⁻¹ := by
  have h : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact mul_pos_of_neg_of_neg (by linarith) zeta_cont_half_neg

/-- `ζ` has no zero at the (only) real point of the critical line. -/
theorem zetaCont_ne_zero_of_mem_criticalLine_real (x : ℝ)
    (hx : (x : ℂ) ∈ TDLean.Zeta.criticalLine) : TDLean.Zeta.zetaCont (x : ℂ) ≠ 0 := by
  rw [(criticalLine_real_iff x).1 hx]
  exact zetaCont_half_ne_zero

end TDLean.Spectral.CriticalLine
