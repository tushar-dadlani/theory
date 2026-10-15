/-
  TDLean.Spectral.XiGrowthBound

  ORACLE: spectral-theory/XiGrowthBound.v

  WHAT THE ROCQ FILE PROVES. For `XiC = ½ + ½ z (z − 1)(TC z + TC (1 − z))`
  (`RiemannXiEntire.XiC`, `= ξ`): the factored form (`XiC_factored`); `‖1‖ = 1`
  (`Cmod_C1_eq1`); `‖XiC z‖ ≤ ½ + ½ (‖z‖ + 1)² (‖TC z‖ + ‖TC (1 − z)‖)` (`XiC_mod_reduction`);
  `‖TC z‖ ≤ T (Re z)` (`TC_mod_le`, independent of `Im z`); with
  `Tgb s = (1 − e^{−π})⁻¹ (s/π)^{s/2} e^{−s/2} · e^{−π/2}/(π/2)`: `T s ≤ Tgb s` for `s ≥ ½`
  (`T_le_Tgb`, = `TGrowthBound.T_growth`), and
    `‖XiC z‖ ≤ ½ + (‖z‖ + 1)² · Tgb (‖z‖ + 1)`                       (`XiC_growth`).
  All 6 Rocq results and the definition `Tgb` are ported with their names.

  BEYOND ROCQ.
  * `XiC_order1_bound`: the header's announced `XiC_order1_bound`, which the Rocq file does
    NOT prove (it stops at `XiC_growth`): `‖XiC z‖ ≤ exp (4 (‖z‖ + 2) log (‖z‖ + 2))`, with
    the explicit constant `Kxi = 4` (from `Tgb s ≤ s^{s/2}`, `Tgb_le_rpow`). `xi_order1_bound`
    is the same for `TDLean.FE.xi` (`TDLean.FE.Growth` notes this order bound is not proved
    there). This is the upper half of "ξ has order 1" (order `≤ 1`); no lower bound and no
    Hadamard product is proved.

  FINDINGS. All true as stated, nothing vacuous. The header lists `XiC_order1_bound` as a
  result; it is not a Rocq theorem (only a comment), proved here as above. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.TGrowthBound
import TDLean.Spectral.CImproperIntegral

namespace TDLean.Spectral.XiGrowthBound

open Real MeasureTheory Set
open TDLean.Spectral.RiemannXiEntire (XiC XiC_eq)
open TDLean.Spectral.ThetaTailEntire (TC wkerC Cmod_wkerC)
open TDLean.Spectral.MellinTail (T wker)

/-- ORACLE: spectral-theory/XiGrowthBound.v : XiC_factored.
`XiC z = ½ + ½ (z ((z − 1)(TC z + TC (1 − z))))`. -/
theorem XiC_factored (z : ℂ) :
    XiC z = ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) * (z * ((z - 1) * (TC z + TC (1 - z)))) := by
  rw [XiC_eq]; push_cast; ring

/-- ORACLE: spectral-theory/XiGrowthBound.v : Cmod_C1_eq1. -/
theorem Cmod_C1_eq1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/XiGrowthBound.v : XiC_mod_reduction.
`‖XiC z‖ ≤ ½ + ½ (‖z‖ + 1)² (‖TC z‖ + ‖TC (1 − z)‖)`. -/
theorem XiC_mod_reduction (z : ℂ) :
    ‖XiC z‖ ≤ 2⁻¹ + 2⁻¹ * (‖z‖ + 1) ^ 2 * (‖TC z‖ + ‖TC (1 - z)‖) := by
  rw [XiC_factored]
  have h12 : ‖((2⁻¹ : ℝ) : ℂ)‖ = 2⁻¹ := by rw [Complex.norm_real]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [h12, norm_mul, h12, norm_mul, norm_mul]
  have hz := norm_nonneg z
  have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_one])
  have hW : ‖TC z + TC (1 - z)‖ ≤ ‖TC z‖ + ‖TC (1 - z)‖ := norm_add_le _ _
  have hS : 0 ≤ ‖TC z‖ + ‖TC (1 - z)‖ := by positivity
  have h1 : ‖z‖ * (‖z - 1‖ * ‖TC z + TC (1 - z)‖) ≤
      (‖z‖ + 1) ^ 2 * (‖TC z‖ + ‖TC (1 - z)‖) := by
    calc ‖z‖ * (‖z - 1‖ * ‖TC z + TC (1 - z)‖)
        ≤ (‖z‖ + 1) * ((‖z‖ + 1) * (‖TC z‖ + ‖TC (1 - z)‖)) :=
          mul_le_mul (by linarith) (mul_le_mul hz1 hW (norm_nonneg _) (by linarith))
            (by positivity) (by linarith)
      _ = (‖z‖ + 1) ^ 2 * (‖TC z‖ + ‖TC (1 - z)‖) := by ring
  nlinarith

/-- ORACLE: spectral-theory/XiGrowthBound.v : TC_mod_le. `‖TC z‖ ≤ T (Re z)`. -/
theorem TC_mod_le (z : ℂ) : ‖TC z‖ ≤ T z.re := by
  rw [ThetaTailEntire.TC, MellinTail.T]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => Cmod_wkerC z u

/-- ORACLE (definition): spectral-theory/XiGrowthBound.v : Tgb.
`(1 − e^{−π})⁻¹ · ((s/π)^{s/2} e^{−s/2}) · (e^{−π/2}/(π/2))`. -/
noncomputable def Tgb (s : ℝ) : ℝ :=
  (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2))) *
    (Real.exp (-(π / 2)) / (π / 2))

/-- ORACLE: spectral-theory/XiGrowthBound.v : T_le_Tgb. `T s ≤ Tgb s` for `s ≥ ½`. -/
theorem T_le_Tgb (s : ℝ) (hs : 1 / 2 ≤ s) : T s ≤ Tgb s := TGrowthBound.T_growth s hs

/-- ORACLE: spectral-theory/XiGrowthBound.v : XiC_growth.
`‖XiC z‖ ≤ ½ + (‖z‖ + 1)² · Tgb (‖z‖ + 1)`. -/
theorem XiC_growth (z : ℂ) : ‖XiC z‖ ≤ 2⁻¹ + (‖z‖ + 1) ^ 2 * Tgb (‖z‖ + 1) := by
  have hz := norm_nonneg z
  have hre := Complex.abs_re_le_norm z
  set M := ‖z‖ + 1
  have hM : 1 / 2 ≤ M := by simp only [M]; linarith
  have hA : ‖TC z‖ ≤ Tgb M :=
    (TC_mod_le z).trans ((TGrowthBound.T_mono _ _ (by
      simp only [M]; linarith [le_abs_self z.re])).trans (T_le_Tgb M hM))
  have hB : ‖TC (1 - z)‖ ≤ Tgb M := by
    refine (TC_mod_le _).trans ((TGrowthBound.T_mono _ _ ?_).trans (T_le_Tgb M hM))
    simp only [Complex.sub_re, Complex.one_re, M]
    linarith [neg_abs_le z.re]
  refine (XiC_mod_reduction z).trans ?_
  have hM2 : 0 ≤ 2⁻¹ * M ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hA hB) hM2]

/-! ## Beyond Rocq: the order-one bound announced in the header -/

theorem Tgb_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Tgb s := by
  have := ThetaTailBounds.exp_neg_pi_lt_one
  have hc : 0 < (1 - Real.exp (-π))⁻¹ := inv_pos.2 (by linarith)
  have := Real.pi_pos
  have : 0 ≤ (s / π) ^ (s / 2) := Real.rpow_nonneg (by positivity) _
  unfold Tgb; positivity

/-- `Tgb s ≤ s^{s/2}` for `s ≥ 1`. -/
theorem Tgb_le_rpow (s : ℝ) (hs : 1 ≤ s) : Tgb s ≤ s ^ (s / 2) := by
  have hpi := Real.pi_gt_three
  have hc1 : (1 - Real.exp (-π))⁻¹ < 20 / 19 := by
    have := ThetaTailBounds.one_div_one_sub_exp_neg_pi_lt; rwa [one_div] at this
  have hc1p : 0 < (1 - Real.exp (-π))⁻¹ := by
    have := ThetaTailBounds.exp_neg_pi_lt_one; exact inv_pos.2 (by linarith)
  have hc2 : Real.exp (-(π / 2)) / (π / 2) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : Real.exp (-(π / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hc2p : 0 ≤ Real.exp (-(π / 2)) / (π / 2) := by positivity
  have hp1 : (s / π) ^ (s / 2) ≤ s ^ (s / 2) :=
    Real.rpow_le_rpow (by positivity) (div_le_self (by linarith) (by linarith)) (by linarith)
  have he : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hq : (s / π) ^ (s / 2) * Real.exp (-(s / 2)) ≤ s ^ (s / 2) := by
    calc (s / π) ^ (s / 2) * Real.exp (-(s / 2)) ≤ s ^ (s / 2) * 1 :=
          mul_le_mul hp1 he (Real.exp_pos _).le (by positivity)
      _ = _ := mul_one _
  have hq0 : 0 ≤ (s / π) ^ (s / 2) * Real.exp (-(s / 2)) := by positivity
  have hss : 0 ≤ s ^ (s / 2) := by positivity
  unfold Tgb
  calc (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2))) *
        (Real.exp (-(π / 2)) / (π / 2))
      ≤ (20 / 19) * s ^ (s / 2) * (2 / 3) := by
        apply mul_le_mul _ hc2 hc2p (by positivity)
        exact mul_le_mul hc1.le hq hq0 (by norm_num)
    _ ≤ s ^ (s / 2) := by nlinarith

/-- **Beyond Rocq** (the header's `XiC_order1_bound`, not proved in Rocq).
`‖XiC z‖ ≤ exp (4 (‖z‖ + 2) log (‖z‖ + 2))`. -/
theorem XiC_order1_bound (z : ℂ) :
    ‖XiC z‖ ≤ Real.exp (4 * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
  have hz := norm_nonneg z
  set M := ‖z‖ + 1 with hMdef
  set N := ‖z‖ + 2 with hNdef
  have hM1 : 1 ≤ M := by linarith
  have hMN : M ≤ N := by linarith
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- `M^{M/2} ≤ N^{N/2}` and `M² ≤ N²`
  have hpow : M ^ (M / 2) ≤ N ^ (N / 2) :=
    (Real.rpow_le_rpow (by linarith) hMN (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hx1 : 1 ≤ N ^ (N / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hgrow := XiC_growth z
  have hT := Tgb_le_rpow M hM1
  have hM2 : M ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hMN 2
  have hstep : ‖XiC z‖ ≤ 2⁻¹ + N ^ 2 * N ^ (N / 2) := by
    refine hgrow.trans ?_
    have : M ^ 2 * Tgb M ≤ N ^ 2 * N ^ (N / 2) :=
      mul_le_mul hM2 (hT.trans hpow) (Tgb_nonneg M (by linarith)) (by positivity)
    linarith
  -- `½ + N² N^{N/2} ≤ N³ N^{N/2} = N^{N/2+3} = exp((N/2+3) log N) ≤ exp(4 N log N)`
  have hN3 : 2⁻¹ + N ^ 2 * N ^ (N / 2) ≤ N ^ 3 * N ^ (N / 2) := by
    have h1 : N ^ 2 * 1 ≤ N ^ 2 * N ^ (N / 2) := mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h2 : 2 * N ^ 2 ≤ N ^ 3 := by nlinarith
    nlinarith
  have hexp : N ^ 3 * N ^ (N / 2) = Real.exp ((N / 2 + 3) * Real.log N) := by
    have e1 : N ^ (N / 2) = Real.exp (Real.log N * (N / 2)) := Real.rpow_def_of_pos hN0 _
    have e2 : N ^ 3 = Real.exp (3 * Real.log N) := by
      rw [← Real.exp_log (pow_pos hN0 3), Real.log_pow]; norm_num
    rw [e1, e2, ← Real.exp_add]; ring_nf
  refine hstep.trans (hN3.trans ?_)
  rw [hexp]
  apply Real.exp_le_exp.2
  nlinarith

/-- `XiC_order1_bound` for the repository's `ξ = TDLean.FE.xi`. -/
theorem xi_order1_bound (z : ℂ) :
    ‖TDLean.FE.xi z‖ ≤ Real.exp (4 * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
  rw [← RiemannXiEntire.XiC_eq_xi]; exact XiC_order1_bound z

end TDLean.Spectral.XiGrowthBound
