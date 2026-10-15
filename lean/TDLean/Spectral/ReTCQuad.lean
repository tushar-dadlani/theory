/-
  TDLean.Spectral.ReTCQuad

  ORACLE: spectral-theory/ReTCQuad.v

  WHAT THE ROCQ FILE PROVES. One theorem: for `n > 0`, `L ≥ 0`,
    `|Re TC(½ + it) − msum (gint t) 0 (L/n) n|
       ≤ Mfin t L · L³/(24 n²) + Cc e^{−π e^L}/π`                       (`ReTC_quadrature`),
  i.e. the improper Mellin integral `Re TC` on the critical line is a finite composite
  midpoint sum of the x-space integrand `gint t` (`IntegrandLip.gint`), with a two-part error:
  midpoint quadrature (`CompositeQuad.composite_midpoint_ab`, Lipschitz constant
  `IntegrandLip.Mfin`) plus truncation at `X = e^L` (`ReTCTailBound.ReTC_tail_bound`, moved
  to x-space by `XSpaceWire.ReTC_xspace`). Ported with its name.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `xir_quadrature`: the same for Riemann's `Ξ(t) = xir t` (`= ξ(½ + it)`,
    `CoherenceSingularity.xir_eq_xi`), via `Ξ(t) = ½ − (t² + ¼) Re TC(½ + it)`
    (`ReTCTailBound.xir_eq_ReTC`); `Zline_quadrature` for `TDLean.FE.Zline`
    (`XirIntegralReduction.xir_eq_Zline`); `xi_crit_quadrature` for `TDLean.FE.xi`.
  * `truncation_log5_lt`: at `L = log 5` the truncation term is `< 10⁻⁷` (kernel-checked from
    `e > 2.718`, `π > 3.14`); the header's "5e-8" is a comment, consistent with this bound.
  * `ReTC_quadrature_16_log5`: at `t = 16`, `L = log 5` (`IntegrandLip.Mfin_16_log5_lt`):
    `|Re TC(½ + 16i) − msum| < 3/n² + 10⁻⁷`.

  FINDINGS. True as stated; nothing vacuous. It is an error bound for a computable sum, not a
  value: no value or sign of `Re TC` or `Ξ` at any point is claimed or proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XSpaceWire
import TDLean.Spectral.CompositeQuad
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.XirIntegralReduction

namespace TDLean.Spectral.ReTCQuad

open Real
open TDLean.Spectral.ThetaTailEntire (TC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.IntegrandLip (gint Mfin)
open TDLean.Spectral.CompositeQuad (msum)
open TDLean.Spectral.ReTCTailBound (Cc)

/-- ORACLE: spectral-theory/ReTCQuad.v : ReTC_quadrature.
For `n > 0`, `L ≥ 0`: `|Re TC(½ + it) − msum (gint t) 0 (L/n) n|
≤ Mfin t L · L³/(24 n²) + Cc e^{−π e^L}/π`. -/
theorem ReTC_quadrature (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |(TC (crit t)).re - msum (gint t) 0 (L / n) n|
      ≤ Mfin t L * L ^ 3 / (24 * (n : ℝ) ^ 2) + Cc * Real.exp (-(π * Real.exp L)) / π := by
  have HT := XSpaceWire.ReTC_xspace_tail_bound t L hL
  have HQ := CompositeQuad.composite_midpoint_ab (gint t) (IntegrandLip.dgint t) 0 L (Mfin t L)
    n hn hL (IntegrandLip.Mfin_nonneg t L)
    (fun y hy => IntegrandLip.gint_deriv t y hy.1)
    (fun y z hy hz => IntegrandLip.dgint_lip t L y z hy hz)
  rw [sub_zero] at HQ
  calc |(TC (crit t)).re - msum (gint t) 0 (L / n) n|
      = |((TC (crit t)).re - ∫ x in (0 : ℝ)..L, gint t x)
          + ((∫ x in (0 : ℝ)..L, gint t x) - msum (gint t) 0 (L / n) n)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **Beyond Rocq.** The same for Riemann's `Ξ(t) = xir t`: with `S = msum (gint t) 0 (L/n) n`,
`|Ξ(t) − (½ − (t² + ¼) S)| ≤ (t² + ¼) (Mfin t L · L³/(24 n²) + Cc e^{−π e^L}/π)`. -/
theorem xir_quadrature (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |xir t - (1 / 2 - (t ^ 2 + 1 / 4) * msum (gint t) 0 (L / n) n)|
      ≤ (t ^ 2 + 1 / 4) * (Mfin t L * L ^ 3 / (24 * (n : ℝ) ^ 2)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [ReTCTailBound.xir_eq_ReTC]
  have hp : 0 ≤ t ^ 2 + 1 / 4 := by positivity
  rw [show 1 / 2 - (t ^ 2 + 1 / 4) * (TC (crit t)).re -
      (1 / 2 - (t ^ 2 + 1 / 4) * msum (gint t) 0 (L / n) n) =
      -((t ^ 2 + 1 / 4) * ((TC (crit t)).re - msum (gint t) 0 (L / n) n)) by ring,
    abs_neg, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (ReTC_quadrature t L n hn hL) hp

/-- **Beyond Rocq.** `xir_quadrature` for the repository's `TDLean.FE.Zline` (`= Ξ`). -/
theorem Zline_quadrature (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |TDLean.FE.Zline t - (1 / 2 - (t ^ 2 + 1 / 4) * msum (gint t) 0 (L / n) n)|
      ≤ (t ^ 2 + 1 / 4) * (Mfin t L * L ^ 3 / (24 * (n : ℝ) ^ 2)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [← XirIntegralReduction.xir_eq_Zline]; exact xir_quadrature t L n hn hL

/-- **Beyond Rocq.** `xir_quadrature` for `ξ(½ + it)` (`TDLean.FE.xi`), in `ℂ`. -/
theorem xi_crit_quadrature (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    ‖TDLean.FE.xi (1 / 2 + t * Complex.I)
        - ((1 / 2 - (t ^ 2 + 1 / 4) * msum (gint t) 0 (L / n) n : ℝ) : ℂ)‖
      ≤ (t ^ 2 + 1 / 4) * (Mfin t L * L ^ 3 / (24 * (n : ℝ) ^ 2)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [CoherenceSingularity.xir_eq_xi, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact xir_quadrature t L n hn hL

/-- **Beyond Rocq.** At `L = log 5` the truncation term is `< 10⁻⁷`. -/
theorem truncation_log5_lt :
    Cc * Real.exp (-(π * Real.exp (Real.log 5))) / π < 1 / 10 ^ 7 := by
  rw [Real.exp_log (by norm_num)]
  have hC := ReTCTailBound.Cc_lt
  have hC0 := ReTCTailBound.Cc_pos
  have hpi := Real.pi_gt_d2
  have he := Real.exp_one_gt_d9
  -- `e^{5π} ≥ e^{15} · e^{7/10} ≥ 2.718^{15} · 1.7`
  have h15 : (2.718 : ℝ) ^ 15 < Real.exp 1 ^ 15 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have h07 : (1.7 : ℝ) ≤ Real.exp (7 / 10) := by
    have := Real.add_one_le_exp (7 / 10 : ℝ); norm_num at this ⊢; linarith
  have hE : (2.718 : ℝ) ^ 15 * 1.7 ≤ Real.exp (π * 5) := by
    have : Real.exp 1 ^ 15 * Real.exp (7 / 10) ≤ Real.exp (π * 5) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    nlinarith [Real.exp_pos (7 / 10 : ℝ)]
  have hEp : 0 < Real.exp (π * 5) := Real.exp_pos _
  rw [Real.exp_neg, div_lt_div_iff₀ Real.pi_pos (by norm_num)]
  have hinv : (Real.exp (π * 5))⁻¹ ≤ ((2.718 : ℝ) ^ 15 * 1.7)⁻¹ :=
    inv_anti₀ (by norm_num) hE
  have hinv0 : 0 ≤ (Real.exp (π * 5))⁻¹ := inv_nonneg.2 hEp.le
  calc Cc * (Real.exp (π * 5))⁻¹ * 10 ^ 7 ≤ 20 / 19 * ((2.718 : ℝ) ^ 15 * 1.7)⁻¹ * 10 ^ 7 := by
        gcongr
    _ < 1 * π := by norm_num; linarith

/-- **Beyond Rocq.** A concrete instance: `|Re TC(½ + 16i) − msum (gint 16) 0 (log 5/n) n|
< 3/n² + 10⁻⁷` for every `n > 0`. -/
theorem ReTC_quadrature_16_log5 (n : ℕ) (hn : 0 < n) :
    |(TC (crit 16)).re - msum (gint 16) 0 (Real.log 5 / n) n| < 3 / (n : ℝ) ^ 2 + 1 / 10 ^ 7 := by
  have h := ReTC_quadrature 16 (Real.log 5) n hn (Real.log_nonneg (by norm_num))
  have hM := IntegrandLip.Mfin_16_log5_lt
  have hM0 := IntegrandLip.Mfin_nonneg 16 (Real.log 5)
  have hT := truncation_log5_lt
  have hl0 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hl2 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hq : Mfin 16 (Real.log 5) * Real.log 5 ^ 3 / (24 * (n : ℝ) ^ 2) < 3 / (n : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) hn0]
    have h8 : Real.log 5 ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ hl0 hl2.le 3; norm_num at this; linarith
    have hl3 : 0 < Real.log 5 ^ 3 := pow_pos (Real.log_pos (by norm_num)) 3
    have : Mfin 16 (Real.log 5) * Real.log 5 ^ 3 < 9 * 8 :=
      (mul_lt_mul_of_pos_right hM hl3).trans_le (by linarith)
    nlinarith
  linarith

end TDLean.Spectral.ReTCQuad
