/-
  TDLean.Spectral.ReTCSimpson

  ORACLE: spectral-theory/ReTCSimpson.v

  WHAT THE ROCQ FILE PROVES. One theorem: for `n > 0`, `L ≥ 0`,
    `|Re TC(½ + it) − ssum (gint t) 0 (L/n) n|
       ≤ M4fin t · L⁵/(720 n⁴) + Cc e^{−π e^L}/π`                       (`ReTC_simpson`),
  the composite-Simpson counterpart of `ReTCQuad.ReTC_quadrature`: truncation at `X = e^L`
  (`ReTCTailBound.ReTC_tail_bound`, moved to x-space by `XSpaceWire.ReTC_xspace`) plus
  `SimpsonQuad.composite_simpson_ab` with the third-derivative Lipschitz constant
  `IntegrandLip4.M4fin` (independent of `L`). Ported with its name.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `xir_simpson`: the same for Riemann's `Ξ(t) = xir t` (`= ξ(½ + it)`), via
    `ReTCTailBound.xir_eq_ReTC`; `Zline_simpson` for `TDLean.FE.Zline`
    (`XirIntegralReduction.xir_eq_Zline`); `xi_crit_simpson` for `TDLean.FE.xi`.
  * `gint_simpson_ab`: the quadrature half alone; `ReTC_simpson_limit`:
    `ssum (gint t) 0 (L/n) n → ∫₀^L gint t` as `n → ∞` (fixed `t`, `L ≥ 0`).

  FINDINGS. True as stated; nothing vacuous. An error bound for a computable sum, not a
  value: no value or sign of `Re TC` or `Ξ` is claimed or proved. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XSpaceWire
import TDLean.Spectral.SimpsonQuad
import TDLean.Spectral.IntegrandLip4
import TDLean.Spectral.XirIntegralReduction

namespace TDLean.Spectral.ReTCSimpson

open Real Filter Topology
open TDLean.Spectral.ThetaTailEntire (TC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.IntegrandLip (gint)
open TDLean.Spectral.IntegrandLip4 (M4fin G1 G2 G3)
open TDLean.Spectral.SimpsonQuad (ssum)
open TDLean.Spectral.ReTCTailBound (Cc)

/-- The Simpson part alone: `|∫₀^L gint t − ssum (gint t) 0 (L/n) n| ≤ M4fin t · L⁵/(720 n⁴)`. -/
theorem gint_simpson_ab (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |(∫ x in (0 : ℝ)..L, gint t x) - ssum (gint t) 0 (L / n) n|
      ≤ M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4) := by
  have HQ := SimpsonQuad.composite_simpson_ab (gint t) (G1 t) (G2 t) (G3 t) 0 L (M4fin t)
    n hn hL (IntegrandLip4.M4fin_nonneg t)
    (fun y hy => IntegrandLip4.gint_deriv_1 t y hy.1)
    (fun y hy => IntegrandLip4.gint_deriv_2 t y hy.1)
    (fun y hy => IntegrandLip4.gint_deriv_3 t y hy.1)
    (fun y z hy hz => IntegrandLip4.d3gint_lip t L y z hy hz)
  rwa [sub_zero] at HQ

/-- ORACLE: spectral-theory/ReTCSimpson.v : ReTC_simpson.
For `n > 0`, `L ≥ 0`: `|Re TC(½ + it) − ssum (gint t) 0 (L/n) n|
≤ M4fin t · L⁵/(720 n⁴) + Cc e^{−π e^L}/π`. -/
theorem ReTC_simpson (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |(TC (crit t)).re - ssum (gint t) 0 (L / n) n|
      ≤ M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4) + Cc * Real.exp (-(π * Real.exp L)) / π := by
  have HT := XSpaceWire.ReTC_xspace_tail_bound t L hL
  have HQ := gint_simpson_ab t L n hn hL
  calc |(TC (crit t)).re - ssum (gint t) 0 (L / n) n|
      = |((TC (crit t)).re - ∫ x in (0 : ℝ)..L, gint t x)
          + ((∫ x in (0 : ℝ)..L, gint t x) - ssum (gint t) 0 (L / n) n)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **Beyond Rocq.** The same for Riemann's `Ξ(t) = xir t`: with `S = ssum (gint t) 0 (L/n) n`,
`|Ξ(t) − (½ − (t² + ¼) S)| ≤ (t² + ¼) (M4fin t · L⁵/(720 n⁴) + Cc e^{−π e^L}/π)`. -/
theorem xir_simpson (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |xir t - (1 / 2 - (t ^ 2 + 1 / 4) * ssum (gint t) 0 (L / n) n)|
      ≤ (t ^ 2 + 1 / 4) * (M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [ReTCTailBound.xir_eq_ReTC]
  have hp : 0 ≤ t ^ 2 + 1 / 4 := by positivity
  rw [show 1 / 2 - (t ^ 2 + 1 / 4) * (TC (crit t)).re -
      (1 / 2 - (t ^ 2 + 1 / 4) * ssum (gint t) 0 (L / n) n) =
      -((t ^ 2 + 1 / 4) * ((TC (crit t)).re - ssum (gint t) 0 (L / n) n)) by ring,
    abs_neg, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (ReTC_simpson t L n hn hL) hp

/-- **Beyond Rocq.** `xir_simpson` for the repository's `TDLean.FE.Zline` (`= Ξ`). -/
theorem Zline_simpson (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    |TDLean.FE.Zline t - (1 / 2 - (t ^ 2 + 1 / 4) * ssum (gint t) 0 (L / n) n)|
      ≤ (t ^ 2 + 1 / 4) * (M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [← XirIntegralReduction.xir_eq_Zline]; exact xir_simpson t L n hn hL

/-- **Beyond Rocq.** `xir_simpson` for `ξ(½ + it)` (`TDLean.FE.xi`), in `ℂ`. -/
theorem xi_crit_simpson (t L : ℝ) (n : ℕ) (hn : 0 < n) (hL : 0 ≤ L) :
    ‖TDLean.FE.xi (1 / 2 + t * Complex.I)
        - ((1 / 2 - (t ^ 2 + 1 / 4) * ssum (gint t) 0 (L / n) n : ℝ) : ℂ)‖
      ≤ (t ^ 2 + 1 / 4) * (M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4)
        + Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [CoherenceSingularity.xir_eq_xi, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact xir_simpson t L n hn hL

/-- **Beyond Rocq.** For fixed `t` and `L ≥ 0`, the Simpson sums converge to the finite
integral: `ssum (gint t) 0 (L/n) n → ∫₀^L gint t` as `n → ∞`. -/
theorem ReTC_simpson_limit (t L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => ssum (gint t) 0 (L / n) n) atTop
      (𝓝 (∫ x in (0 : ℝ)..L, gint t x)) := by
  have hb : Tendsto (fun n : ℕ => M4fin t * L ^ 5 / 720 * ((n : ℝ) ^ 4)⁻¹) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 4)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h4.const_mul (M4fin t * L ^ 5 / 720)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_norm, Real.norm_eq_abs, abs_sub_comm]
  calc _ ≤ M4fin t * L ^ 5 / (720 * (n : ℝ) ^ 4) := gint_simpson_ab t L n hn hL
    _ = _ := by field_simp

end TDLean.Spectral.ReTCSimpson
