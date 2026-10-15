/-
  TDLean.Spectral.GammaHalf

  ORACLE: spectral-theory/GammaHalf.v

  WHAT THE ROCQ FILE PROVES. `Γ(1/2) = √π` (`Gam_half`, `Gam_half_Rpower`) by the substitution
  `t = x²` in `Γ(1/2) = ∫₀^∞ t^{−1/2} e^{−t} dt`: the integrand becomes `2 e^{−x²}` (`gg_eq`),
  each finite piece `∫_{a²}^{b²}` is `2 ∫_a^b e^{−x²}` (`cov_half`, via `LocalCoV.cov_local`),
  so `gnear (1/2) 1 = 2 ∫₀¹ e^{−x²}` (`gnear_half`, `int_lower_cv`) and
  `gtail (1/2) 1 = √π − 2 ∫₀¹ e^{−x²}` (`gtail_half`, from `GaussValue.gauss_improper`).
  Hence `ζ(−1) = −1/12` with no hypothesis (`zeta_neg1_unconditional`, discharging
  `ZetaValues.zeta_neg1`). All 14 Rocq lemmas/theorems are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Rpower` is rpow (`t > 0`), `RiemannInt (exp_sq_int a b)` is
  `∫ x in a..b, exp_sq x`, `derivable_pt_lim`/`continuity_pt` are `HasDerivAt`/`ContinuousAt`,
  `Un_cv`/`cv_infty` are `Tendsto`. The proof arguments `H : 0 < 1/2`, `Hc : 0 < 1` of
  `gnear`, `gtail`, `Gam` are dropped (`GammaReal`), so `gnear_half`, `gtail_half`, `Gam_half`
  take none. `gnear_half`/`gtail_half` are proved through the continuous limits `ε → 0⁺`,
  `A → ∞` (`ImproperCv0_iff`, `ImproperCv1_iff`), not along Rocq's square sequences.

  MATHLIB IDENTIFICATIONS. `Gamma_one_half_eq'`: `Real.Gamma (1/2) = √π` re-derived through
  `GammaReal.Gam_eq_Gamma` and the repository's Wallis-route Gaussian integral (not mathlib's
  `Real.Gamma_one_half_eq`); `Gam_half_Rpower` is the statement of `ZetaValues.Gam_half`.

  FINDINGS. All true as stated, none vacuous. `cv_infty_ge` duplicates
  `GammaContinuity.cv_infty_ge` (same statement). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GaussValue
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.ZetaValues

namespace TDLean.Spectral.GammaHalf

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.GammaReal (gnk gtk gnear gtail Gam gnear_spec gtail_spec cont_gnk
  Gam_eq_Gamma)
open TDLean.Spectral.GaussValue (exp_sq exp_sq_int cont_exp_sq gauss_improper_tendsto)
open TDLean.Spectral.ImproperCv0 (ImproperCv0_iff)
open TDLean.Spectral.ImproperCv1 (ImproperCv1_iff)
open TDLean.Spectral.MellinElem (clamp_id)
open TDLean.Spectral.XiTwoSided (zeta_ext)

/-! ## Elementary facts -/

/-- ORACLE: spectral-theory/GammaHalf.v : exp_sq_le1. -/
theorem exp_sq_le1 (x : ℝ) : exp_sq x ≤ 1 := by
  unfold exp_sq; rw [exp_le_one_iff]; nlinarith [sq_nonneg x]

/-- ORACLE: spectral-theory/GammaHalf.v : dsq. -/
theorem dsq (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

/-- ORACLE: spectral-theory/GammaHalf.v : cont_2x. -/
theorem cont_2x (t : ℝ) : ContinuousAt (fun x : ℝ => 2 * x) t := by fun_prop

/-- ORACLE: spectral-theory/GammaHalf.v : gg_eq. `t^{−1/2} e^{−t} dt` at `t = x²` is
`2 e^{−x²} dx`. -/
theorem gg_eq (x : ℝ) (hx : 0 < x) : gnk (1 / 2) 1 (x ^ 2) * (2 * x) = 2 * exp_sq x := by
  unfold gnk exp_sq
  have hR : (x ^ 2) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
    rw [← Real.rpow_natCast_mul hx.le, show ((2 : ℕ) : ℝ) * (1 / 2 - 1) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [hR, one_mul]
  field_simp

/-- ORACLE: spectral-theory/GammaHalf.v : cont_gg. -/
theorem cont_gg (t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => gnk (1 / 2) 1 (t ^ 2) * (2 * t)) t :=
  ContinuousAt.mul (f := fun t : ℝ => gnk (1 / 2) 1 (t ^ 2))
    (ContinuousAt.comp (g := gnk (1 / 2) 1) (f := fun t : ℝ => t ^ 2)
      (cont_gnk (1 / 2) 1 (t ^ 2) (by positivity)) (continuousAt_id.pow 2)) (cont_2x t)

/-- ORACLE: spectral-theory/GammaHalf.v : gtk_eq_gnk. -/
theorem gtk_eq_gnk (u : ℝ) (hu : 1 ≤ u) : gtk (1 / 2) 1 u = gnk (1 / 2) 1 u := by
  unfold gtk gnk; rw [clamp_id u hu]

/-- ORACLE: spectral-theory/GammaHalf.v : cv_infty_ge. -/
theorem cv_infty_ge (u v : ℕ → ℝ) (huv : ∀ k, u k ≤ v k) (hu : Tendsto u atTop atTop) :
    Tendsto v atTop atTop :=
  tendsto_atTop_mono huv hu

/-! ## The change of variables `t = x²` on a finite piece -/

/-- ORACLE: spectral-theory/GammaHalf.v : cov_half.
`∫_{a²}^{b²} t^{−1/2} e^{−t} dt = 2 ∫_a^b e^{−x²} dx` for `0 < a ≤ b`. -/
theorem cov_half (a b lo hi : ℝ) (ha : 0 < a) (hab : a ≤ b) (hlo : lo = a ^ 2)
    (hhi : hi = b ^ 2) : ∫ t in lo..hi, gnk (1 / 2) 1 t = 2 * ∫ x in a..b, exp_sq x := by
  subst hlo hhi
  have E := LocalCoV.cov_local (fun x => x ^ 2) (fun x => 2 * x) (gnk (1 / 2) 1) a b hab
    (fun t _ _ => dsq t) (fun t _ _ => cont_2x t)
    (fun t hat htb => ⟨by nlinarith, by nlinarith⟩)
    (fun u hu _ => cont_gnk _ _ u (lt_of_lt_of_le (by positivity) hu))
  rw [← E, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  exact gg_eq t (ha.trans_le ht.1)

/-! ## The near piece `gnear (1/2) 1 = 2 ∫₀¹ e^{−x²}` -/

/-- `x ↦ ∫_x¹ e^{−y²} dy` is continuous. -/
theorem continuous_int_lower : Continuous fun x : ℝ => ∫ y in x..1, exp_sq y := by
  have h := (intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => exp_sq_int a b) 1).neg
  refine h.congr fun x => ?_
  exact (intervalIntegral.integral_symm (f := exp_sq) (μ := volume) 1 x).symm

/-- ORACLE: spectral-theory/GammaHalf.v : int_lower_cv. -/
theorem int_lower_cv (c : ℕ → ℝ) (_hc0 : ∀ k, 0 ≤ c k) (_hc1 : ∀ k, c k ≤ 1)
    (hcv : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in c k..1, exp_sq x) atTop (𝓝 (∫ x in (0 : ℝ)..1, exp_sq x)) :=
  (continuous_int_lower.tendsto 0).comp hcv

/-- ORACLE: spectral-theory/GammaHalf.v : gnear_half. `gnear (1/2) 1 = 2 ∫₀¹ e^{−x²}`. -/
theorem gnear_half : gnear (1 / 2) 1 = 2 * ∫ x in (0 : ℝ)..1, exp_sq x := by
  have h1 := (ImproperCv0_iff _ _).1 (gnear_spec (1 / 2) 1 (by norm_num) zero_le_one)
  have hs : Tendsto (fun e : ℝ => 2 * ∫ x in √e..1, exp_sq x) (𝓝[>] 0)
      (𝓝 (2 * ∫ x in (0 : ℝ)..1, exp_sq x)) := by
    have hc : Continuous fun e : ℝ => 2 * ∫ x in √e..1, exp_sq x :=
      continuous_const.mul (continuous_int_lower.comp Real.continuous_sqrt)
    have := hc.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (hs.congr' ?_)
  have hlt : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hlt] with e he he1
  have hse : 0 < √e := Real.sqrt_pos.2 he
  exact (cov_half (√e) 1 e 1 hse (Real.sqrt_le_one.mpr he1.le)
    (Real.sq_sqrt he.le).symm (by norm_num)).symm

/-! ## The tail piece `gtail (1/2) 1 = √π − 2 ∫₀¹ e^{−x²}` -/

/-- ORACLE: spectral-theory/GammaHalf.v : gtail_half. -/
theorem gtail_half : gtail (1 / 2) 1 = √π - 2 * ∫ x in (0 : ℝ)..1, exp_sq x := by
  have h1 := (ImproperCv1_iff _ _).1 (gtail_spec (1 / 2) 1 one_pos)
  have hs : Tendsto (fun A : ℝ => 2 * (∫ x in (0 : ℝ)..√A, exp_sq x) -
      2 * ∫ x in (0 : ℝ)..1, exp_sq x) atTop (𝓝 (√π - 2 * ∫ x in (0 : ℝ)..1, exp_sq x)) := by
    have h := ((gauss_improper_tendsto.comp Real.tendsto_sqrt_atTop).const_mul 2).sub_const
      (2 * ∫ x in (0 : ℝ)..1, exp_sq x)
    rwa [show 2 * (√π / 2) = √π by ring] at h
  refine tendsto_nhds_unique h1 (hs.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with A hA
  have hsA : 1 ≤ √A := Real.one_le_sqrt.mpr hA
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (exp_sq_int _ _) (exp_sq_int _ _),
    ← cov_half 1 (√A) 1 A one_pos hsA (by norm_num) (Real.sq_sqrt (by linarith)).symm]
  refine (intervalIntegral.integral_congr fun t ht => ?_)
  rw [uIcc_of_le hA] at ht
  exact (gtk_eq_gnk t ht.1).symm

/-! ## `Γ(1/2) = √π` -/

/-- ORACLE: spectral-theory/GammaHalf.v : Gam_half. **`Γ(1/2) = √π`.** -/
theorem Gam_half : Gam (1 / 2) = √π := by
  rw [Gam, GammaReal.mellin, gnear_half, gtail_half]; ring

/-- ORACLE: spectral-theory/GammaHalf.v : Gam_half_Rpower. `Γ(1/2) = π^{1/2}`. -/
theorem Gam_half_Rpower : Gam (1 / 2) = π ^ (1 / 2 : ℝ) := by
  rw [Gam_half, Real.sqrt_eq_rpow]

/-- `Real.Gamma (1/2) = √π`, re-derived through `Gam_eq_Gamma` and the repository's
Gaussian integral (independent of mathlib's `Real.Gamma_one_half_eq`). -/
theorem Gamma_one_half_eq' : Real.Gamma (1 / 2) = √π := by
  rw [← Gam_eq_Gamma _ (by norm_num), Gam_half]

/-! ## The payoff: `ζ(−1) = −1/12` -/

/-- ORACLE: spectral-theory/GammaHalf.v : zeta_neg1_unconditional. -/
theorem zeta_neg1_unconditional : zeta_ext (-1) = -(1 / 12) :=
  ZetaValues.zeta_neg1 (by norm_num) Gam_half_Rpower

end TDLean.Spectral.GammaHalf
