/-
  TDLean.Spectral.GammaContinuity

  ORACLE: spectral-theory/GammaContinuity.v

  WHAT THE ROCQ FILE PROVES. An elementary squeeze on `Γ(a+1) = gnear(a+1)1 + gtail(a+1)1`,
  `0 < a < 1`: `1 − a ≤ Γ(a+1) ≤ 1 + e^{−1} a/(1−a)` (`gam_shift_bounds`), from
  * near piece: `gnear 1 1 − a/(a+1) ≤ gnear (a+1) 1 ≤ gnear 1 1` (`t^a ≤ 1` on `(0,1]`,
    `∫₀¹ (1 − t^a) = a/(a+1)`: `nf`, `near_val`, `nf_improper`);
  * tail piece: `gtail 1 1 ≤ gtail (a+1) 1 ≤ e^{−1}/(1−a)` (`t^a ≥ 1` on `[1,∞)`,
    `t^a ≤ e^{a(t−1)}`, `∫₁^∞ e^{(a−1)u−a} = e^{−1}/(1−a)`: `mf`, `mf_val`, `mf_improper`).
  Hence `Γ(a_k/2 + 1) → 1` (`gam_shift_cont`), discharging the hypothesis of
  `ZetaZero.zeta_zero`: `zeta_ext(a_k) → −1/2` (`zeta_zero_unconditional`) and along
  `a_k = 1/(k+2)` (`zeta_ext_zero`). All 31 Rocq lemmas/theorems and the two definitions `nf`,
  `mf` are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Rpower t a` is `t ^ a` (rpow; `Rpower_eq_rpow`, `t > 0`),
  `ln` is `Real.log`, `continuity_pt` is `ContinuousAt`, `derivable_pt_lim` is `HasDerivAt`,
  `Riemann_integrable` is `IntervalIntegrable`, `RiemannInt` is `∫ x in a..b`, `Un_cv` is
  `Tendsto · atTop (𝓝 ·)`, `cv_infty` is `Tendsto · atTop atTop`, `ImproperCv0`/`ImproperCv1`
  are the repository's. `gnear`, `gtail`, `Gam` drop their proof arguments (`GammaReal`).

  MATHLIB IDENTIFICATIONS. `Gam = Real.Gamma` (`GammaReal.Gam_eq_Gamma`), so the squeeze is
  `Gamma_one_add_bounds`: `1 − a ≤ Γ(1 + a) ≤ 1 + e^{−1} a/(1 − a)` for mathlib's `Γ`.
  `ln_le_sub` is `Real.log_le_sub_one_of_pos`; `nf_improper` is `∫_{(0,1]} (1 − t^a) = a/(a+1)`
  (`integral_nf`); `mf_improper` is `∫_{(1,∞)} e^{(a−1)u−a} = e^{−1}/(1−a)` (`integral_mf_Ioi`).

  FINDINGS. All true as stated, none vacuous. `gam_shift_cont` is continuity of mathlib's `Γ`
  at `1` (`ZetaZero.Gam_tendsto_one`, which needs neither `a_k > 0` nor `a_k < 1`); the
  restriction `a_k ∈ (0,1)` in `zeta_zero_unconditional` is unnecessary (`a_k ≠ 0` suffices:
  `ZetaZero.zeta_zero_uncond`). `Hane : a − 1 ≠ 0` in `gtail_upper`/`mf_improper` follows from
  `a < 1`. The squeeze itself is new content beyond continuity: explicit two-sided bounds.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaOne
import TDLean.Spectral.ZetaZero

namespace TDLean.Spectral.GammaContinuity

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.GammaReal (gnk gtk gnear gtail Gam gnear_spec gtail_spec Hf_near
  gtk_int Gam_eq_Gamma)
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff ImproperCv0_of_integrableOn)
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)
open TDLean.Spectral.MellinElem (clamp clamp_id clamp_ge1)
open TDLean.Spectral.XiTwoSided (zeta_ext)

/-! ## Elementary `rpow` bounds -/

/-- ORACLE: spectral-theory/GammaContinuity.v : ln_le_sub. (`Real.log_le_sub_one_of_pos`.) -/
theorem ln_le_sub (t : ℝ) (ht : 0 < t) : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht

/-- ORACLE: spectral-theory/GammaContinuity.v : Rpower_le1. -/
theorem Rpower_le1 (t a : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) : t ^ a ≤ 1 :=
  Real.rpow_le_one ht.le ht1 ha

/-- ORACLE: spectral-theory/GammaContinuity.v : Rpower_ge1. -/
theorem Rpower_ge1 (t a : ℝ) (ht : 1 ≤ t) (ha : 0 ≤ a) : 1 ≤ t ^ a := Real.one_le_rpow ht ha

/-- ORACLE: spectral-theory/GammaContinuity.v : Rpower_exp_ub. `t^a ≤ e^{a(t−1)}` on `t ≥ 1`. -/
theorem Rpower_exp_ub (t a : ℝ) (ht : 1 ≤ t) (ha : 0 ≤ a) : t ^ a ≤ exp (a * (t - 1)) := by
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (ln_le_sub t (by linarith)) ha)

/-- ORACLE: spectral-theory/GammaContinuity.v : exp_le1_neg. -/
theorem exp_le1_neg (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)

/-! ## Limit helpers -/

/-- ORACLE: spectral-theory/GammaContinuity.v : Un_cv_maj_0. -/
theorem Un_cv_maj_0 (u b : ℕ → ℝ) (hle : ∀ n, |u n| ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hle n) hb

/-- ORACLE: spectral-theory/GammaContinuity.v : cv_infty_ge. -/
theorem cv_infty_ge (u v : ℕ → ℝ) (huv : ∀ k, u k ≤ v k) (hu : Tendsto u atTop atTop) :
    Tendsto v atTop atTop :=
  tendsto_atTop_mono huv hu

/-- ORACLE: spectral-theory/GammaContinuity.v : improper_mono0.
Improper integrals on `(0,1]` are monotone in the integrand. -/
theorem improper_mono0 (f : ℝ → ℝ) (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (g : ℝ → ℝ) (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) (If Ig : ℝ)
    (HIf : ImproperCv0 f If) (HIg : ImproperCv0 g Ig)
    (hle : ∀ x, 0 < x → x ≤ 1 → f x ≤ g x) : If ≤ Ig := by
  refine le_of_tendsto_of_tendsto ((ImproperCv0_iff _ _).1 HIf) ((ImproperCv0_iff _ _).1 HIg) ?_
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with e he he1
  exact intervalIntegral.integral_mono_on he1.le (hf e 1 he he1.le) (hg e 1 he he1.le)
    fun x hx => hle x (he.trans_le hx.1) hx.2

/-! ## The near integrand `nf a t = 1 − t^a`, of integral `a/(a+1)` -/

/-- ORACLE: spectral-theory/GammaContinuity.v : nf. `1 − t^a`. -/
noncomputable def nf (a t : ℝ) : ℝ := 1 - t ^ a

/-- ORACLE: spectral-theory/GammaContinuity.v : cont_Rpow. -/
theorem cont_Rpow (a t : ℝ) (ht : 0 < t) : ContinuousAt (fun s : ℝ => s ^ a) t :=
  Real.continuousAt_rpow_const t a (Or.inl ht.ne')

/-- ORACLE: spectral-theory/GammaContinuity.v : cont_nf. -/
theorem cont_nf (a t : ℝ) (ht : 0 < t) : ContinuousAt (nf a) t :=
  continuousAt_const.sub (cont_Rpow a t ht)

/-- ORACLE: spectral-theory/GammaContinuity.v : nf_int. -/
theorem nf_int (a x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : IntervalIntegrable (nf a) volume x y :=
  ContinuousOn.intervalIntegrable fun t ht => by
    rw [uIcc_of_le hxy] at ht
    exact (cont_nf a t (hx.trans_le ht.1)).continuousWithinAt

/-- ORACLE: spectral-theory/GammaContinuity.v : nf_deriv.
`(s − s^{a+1}/(a+1))' = 1 − s^a` at `t > 0`. -/
theorem nf_deriv (a t : ℝ) (ht : 0 < t) (ha1 : 0 < a + 1) :
    HasDerivAt (fun s : ℝ => s - (a + 1)⁻¹ * s ^ (a + 1)) (nf a t) t := by
  have h := ((Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl ht.ne')).const_mul
    (a + 1)⁻¹)
  convert (hasDerivAt_id t).sub h using 1
  rw [nf, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha1.ne', one_mul]

/-- ORACLE: spectral-theory/GammaContinuity.v : near_val.
`∫_e¹ (1 − t^a) = a/(a+1) − e + e^{a+1}/(a+1)`. -/
theorem near_val (a e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (ha1 : 0 < a + 1) :
    ∫ t in e..1, nf a t = a / (a + 1) - e + (a + 1)⁻¹ * e ^ (a + 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => nf_deriv a x (by rw [uIcc_of_le he1] at hx; exact he.trans_le hx.1) ha1)
    (nf_int a e 1 he he1), Real.one_rpow]
  field_simp
  ring

/-- `∫_{(0,1]} (1 − t^a) = a/(a+1)` for `a ≥ 0` (Lebesgue). -/
theorem integral_nf (a : ℝ) (ha : 0 ≤ a) : ∫ t in Ioc (0 : ℝ) 1, nf a t = a / (a + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change ∫ t in (0 : ℝ)..1, (1 - t ^ a) = _
  rw [intervalIntegral.integral_sub
    intervalIntegrable_const (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, Real.one_rpow,
    Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  field_simp
  ring

/-- ORACLE: spectral-theory/GammaContinuity.v : nf_improper. -/
theorem nf_improper (a : ℝ) (ha : 0 ≤ a) (_ha1 : 0 < a + 1) : ImproperCv0 (nf a) (a / (a + 1)) := by
  rw [ImproperCv0_iff, ← integral_nf a ha]
  refine ImproperCv0_of_integrableOn ?_
  have hc : ContinuousOn (nf a) (Icc 0 1) :=
    continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr ha)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-! ## The tail majorant `mf a u = e^{(a−1)u − a}`, of integral `e^{−1}/(1−a)` -/

/-- ORACLE: spectral-theory/GammaContinuity.v : mf. `e^{(a−1)u − a}`. -/
noncomputable def mf (a u : ℝ) : ℝ := exp ((a - 1) * u - a)

theorem continuous_mf (a : ℝ) : Continuous (mf a) := by unfold mf; fun_prop

/-- ORACLE: spectral-theory/GammaContinuity.v : cont_mf. -/
theorem cont_mf (a u : ℝ) : ContinuousAt (mf a) u := (continuous_mf a).continuousAt

/-- ORACLE: spectral-theory/GammaContinuity.v : mf_int. -/
theorem mf_int (a x y : ℝ) : IntervalIntegrable (mf a) volume x y :=
  (continuous_mf a).intervalIntegrable x y

/-- ORACLE: spectral-theory/GammaContinuity.v : mf_deriv. -/
theorem mf_deriv (a u : ℝ) (hane : a - 1 ≠ 0) :
    HasDerivAt (fun s => (a - 1)⁻¹ * exp ((a - 1) * s - a)) (mf a u) u := by
  have hlin : HasDerivAt (fun s => (a - 1) * s - a) (a - 1) u := by
    simpa using ((hasDerivAt_id u).const_mul (a - 1)).sub_const a
  convert (hlin.exp.const_mul (a - 1)⁻¹) using 1
  rw [mf]; field_simp

/-- ORACLE: spectral-theory/GammaContinuity.v : mf_val.
`∫₁^A e^{(a−1)u − a} = (e^{(a−1)A − a} − e^{−1})/(a − 1)`. -/
theorem mf_val (a A : ℝ) (_hA : 1 ≤ A) (hane : a - 1 ≠ 0) :
    ∫ u in (1 : ℝ)..A, mf a u = (exp ((a - 1) * A - a) - exp (-1)) / (a - 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => mf_deriv a x hane)
    (mf_int a 1 A)]
  rw [show (a - 1) * 1 - a = -1 by ring]
  field_simp

/-- ORACLE: spectral-theory/GammaContinuity.v : exp_lin_cv0. -/
theorem exp_lin_cv0 (a : ℝ) (A : ℕ → ℝ) (ha1 : a < 1) (_hA1 : ∀ k, 1 ≤ A k)
    (hinf : Tendsto A atTop atTop) :
    Tendsto (fun k => exp ((a - 1) * A k - a)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-a)
    (hinf.const_mul_atTop_of_neg (by linarith)))

/-- ORACLE: spectral-theory/GammaContinuity.v : mf_improper.
(`Hane : a − 1 ≠ 0` follows from `a < 1`.) -/
theorem mf_improper (a : ℝ) (hane : a - 1 ≠ 0) (ha1 : a < 1) :
    ImproperCv1 (mf a) (exp (-1) / (1 - a)) := by
  rw [ImproperCv1_iff]
  have h : Tendsto (fun A : ℝ => (exp ((a - 1) * A - a) - exp (-1)) / (a - 1)) atTop
      (𝓝 ((0 - exp (-1)) / (a - 1))) :=
    ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-a)
      (tendsto_id.const_mul_atTop_of_neg (by linarith)))).sub_const _).div_const _
  rw [show exp (-1) / (1 - a) = (0 - exp (-1)) / (a - 1) by
    field_simp [show 1 - a ≠ 0 by linarith]; ring]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  exact (mf_val a A hA hane).symm

/-- `∫_{(1,∞)} e^{(a−1)u − a} = e^{−1}/(1 − a)` for `a < 1` (Lebesgue). -/
theorem integral_mf_Ioi (a : ℝ) (ha1 : a < 1) :
    IntegrableOn (mf a) (Ioi 1) ∧ ∫ u in Ioi (1 : ℝ), mf a u = exp (-1) / (1 - a) :=
  (ImproperCv1.ImproperCv1_iff_integral_Ioi (fun x y => mf_int a x y)
    (fun _ _ => (exp_pos _).le) _).1 (mf_improper a (by linarith) ha1)

/-! ## The four one-sided bounds -/

/-- ORACLE: spectral-theory/GammaContinuity.v : gnk_shift_le. -/
theorem gnk_shift_le (a t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) :
    gnk (a + 1) 1 t ≤ gnk 1 1 t := by
  unfold gnk
  rw [add_sub_cancel_right, sub_self, Real.rpow_zero]
  exact mul_le_mul_of_nonneg_right (Rpower_le1 t a ht ht1 ha) (exp_pos _).le

/-- ORACLE: spectral-theory/GammaContinuity.v : gtk_shift_ge. -/
theorem gtk_shift_ge (a u : ℝ) (_hu : 1 ≤ u) (ha : 0 ≤ a) : gtk 1 1 u ≤ gtk (a + 1) 1 u := by
  unfold gtk
  rw [add_sub_cancel_right, sub_self, Real.rpow_zero]
  exact mul_le_mul_of_nonneg_right (Rpower_ge1 _ a (clamp_ge1 u) ha) (exp_pos _).le

/-- ORACLE: spectral-theory/GammaContinuity.v : gtk_shift_mf. -/
theorem gtk_shift_mf (a u : ℝ) (hu : 1 ≤ u) (ha : 0 ≤ a) : gtk (a + 1) 1 u ≤ mf a u := by
  unfold gtk mf
  rw [clamp_id u hu, add_sub_cancel_right, one_mul]
  calc u ^ a * exp (-u) ≤ exp (a * (u - 1)) * exp (-u) :=
        mul_le_mul_of_nonneg_right (Rpower_exp_ub u a hu ha) (exp_pos _).le
    _ = exp ((a - 1) * u - a) := by rw [← exp_add]; ring_nf

/-- ORACLE: spectral-theory/GammaContinuity.v : gnear_upper. -/
theorem gnear_upper (a : ℝ) (ha : 0 ≤ a) (_H : 0 < a + 1) : gnear (a + 1) 1 ≤ gnear 1 1 :=
  improper_mono0 _ (Hf_near (a + 1) 1) _ (Hf_near 1 1) _ _
    (gnear_spec (a + 1) 1 (by linarith) zero_le_one) (gnear_spec 1 1 one_pos zero_le_one)
    fun x hx hx1 => gnk_shift_le a x hx hx1 ha

/-- ORACLE: spectral-theory/GammaContinuity.v : gnear_lower. -/
theorem gnear_lower (a : ℝ) (ha : 0 ≤ a) (H : 0 < a + 1) :
    gnear 1 1 - a / (a + 1) ≤ gnear (a + 1) 1 := by
  have hfg : ∀ x y, 0 < x → x ≤ y →
      IntervalIntegrable (fun t => gnk 1 1 t + (-1) * gnk (a + 1) 1 t) volume x y :=
    fun x y hx hxy => (Hf_near 1 1 x y hx hxy).add ((Hf_near (a + 1) 1 x y hx hxy).const_mul _)
  have hcomb : ImproperCv0 (fun t => gnk 1 1 t + (-1) * gnk (a + 1) 1 t)
      (gnear 1 1 + (-1) * gnear (a + 1) 1) :=
    (ImproperCv0_iff _ _).2 (ImproperCv0.improper_linear0 _ _ (-1) (Hf_near 1 1)
      (Hf_near (a + 1) 1) ((ImproperCv0_iff _ _).1 (gnear_spec 1 1 one_pos zero_le_one))
      ((ImproperCv0_iff _ _).1 (gnear_spec (a + 1) 1 H zero_le_one)))
  have hb := improper_mono0 _ hfg (nf a) (nf_int a) _ _ hcomb (nf_improper a ha H)
    fun x hx hx1 => by
      unfold gnk nf
      rw [add_sub_cancel_right, sub_self, Real.rpow_zero, one_mul, one_mul]
      have h1 := Rpower_le1 x a hx hx1 ha
      have h2 := exp_le1_neg x hx.le
      have h3 := exp_pos (-x)
      nlinarith
  linarith

/-- ORACLE: spectral-theory/GammaContinuity.v : gtail_lower. -/
theorem gtail_lower (a : ℝ) (ha : 0 ≤ a) : gtail 1 1 ≤ gtail (a + 1) 1 :=
  ZetaZero.improper_mono _ _ (gtk_int 1 1) (gtk_int (a + 1) 1) _ _ (gtail_spec 1 1 one_pos)
    (gtail_spec (a + 1) 1 one_pos) fun u hu => gtk_shift_ge a u hu ha

/-- ORACLE: spectral-theory/GammaContinuity.v : gtail_upper. -/
theorem gtail_upper (a : ℝ) (ha : 0 ≤ a) (hane : a - 1 ≠ 0) (ha1 : a < 1) :
    gtail (a + 1) 1 ≤ exp (-1) / (1 - a) :=
  ZetaZero.improper_mono _ _ (gtk_int (a + 1) 1) (mf_int a) _ _ (gtail_spec (a + 1) 1 one_pos)
    (mf_improper a hane ha1) fun u hu => gtk_shift_mf a u hu ha

/-! ## The squeeze `1 − a ≤ Γ(a+1) ≤ 1 + e^{−1} a/(1−a)` -/

/-- ORACLE: spectral-theory/GammaContinuity.v : gam_shift_bounds. -/
theorem gam_shift_bounds (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (H : 0 < a + 1) :
    1 - a ≤ Gam (a + 1) ∧ Gam (a + 1) ≤ 1 + exp (-1) * (a / (1 - a)) := by
  unfold Gam GammaReal.mellin
  have HN1 := GammaOne.gnear_1
  have HT1 := GammaOne.gtail_1
  have NL := gnear_lower a ha0.le H
  have NU := gnear_upper a ha0.le H
  have TL := gtail_lower a ha0.le
  have TU := gtail_upper a ha0.le (by linarith) ha1
  have hle : a / (a + 1) ≤ a := by
    rw [div_le_iff₀ H]; nlinarith
  have heq : exp (-1) / (1 - a) = exp (-1) + exp (-1) * (a / (1 - a)) := by
    field_simp [show 1 - a ≠ 0 by linarith]; ring
  constructor <;> linarith

/-- The squeeze for mathlib's `Γ`: `1 − a ≤ Γ(1 + a) ≤ 1 + e^{−1} a/(1 − a)`, `0 < a < 1`. -/
theorem Gamma_one_add_bounds (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    1 - a ≤ Real.Gamma (1 + a) ∧ Real.Gamma (1 + a) ≤ 1 + exp (-1) * (a / (1 - a)) := by
  rw [add_comm, ← Gam_eq_Gamma _ (by linarith)]
  exact gam_shift_bounds a ha0 ha1 (by linarith)

/-! ## `Γ(a/2 + 1) → 1`, discharging `ZetaZero`'s hypothesis -/

/-- ORACLE: spectral-theory/GammaContinuity.v : gam_shift_cont.
(By the squeeze, as in Rocq. `ZetaZero.Gam_tendsto_one` needs only `a_k → 0`.) -/
theorem gam_shift_cont (a : ℕ → ℝ) (ha0 : ∀ k, 0 < a k) (ha1 : ∀ k, a k < 1)
    (hcv : Tendsto a atTop (𝓝 0)) (H : ∀ k, 0 < a k / 2 + 1) :
    Tendsto (fun k => Gam (a k / 2 + 1)) atTop (𝓝 1) := by
  refine ZetaZero.Un_cv_shift0 _ _ (Un_cv_maj_0 _ a (fun k => ?_) hcv)
  have hk0 := ha0 k
  have hk1 := ha1 k
  obtain ⟨hL, hU⟩ := gam_shift_bounds (a k / 2) (by linarith) (by linarith) (H k)
  have hd : 0 < 1 - a k / 2 := by linarith
  have hX : a k / 2 / (1 - a k / 2) ≤ a k := by
    rw [div_le_iff₀ hd]; nlinarith
  have hX0 : 0 ≤ a k / 2 / (1 - a k / 2) := div_nonneg (by linarith) hd.le
  have he1 : exp (-1) ≤ 1 := exp_le1_neg 1 zero_le_one
  have he0 := exp_pos (-1)
  have hkey : exp (-1) * (a k / 2 / (1 - a k / 2)) ≤ a k := by nlinarith
  rw [abs_le]; constructor <;> linarith

/-! ## The payoff: `ζ(0) = −1/2` with no hypothesis on `Γ` -/

/-- ORACLE: spectral-theory/GammaContinuity.v : zeta_zero_unconditional. -/
theorem zeta_zero_unconditional (a : ℕ → ℝ) (ha0 : ∀ k, 0 < a k) (ha1 : ∀ k, a k < 1)
    (hcv : Tendsto a atTop (𝓝 0)) (hp : ∀ k, 0 < a k / 2 + 1) :
    Tendsto (fun k => zeta_ext (a k)) atTop (𝓝 (-(1 / 2))) :=
  ZetaZero.zeta_zero a ha0 ha1 hcv hp (gam_shift_cont a ha0 ha1 hcv hp)

/-- ORACLE: spectral-theory/GammaContinuity.v : zeta_ext_zero.
`zeta_ext (1/(k+2)) → −1/2`. -/
theorem zeta_ext_zero : Tendsto (fun k : ℕ => zeta_ext (2 + (k : ℝ))⁻¹) atTop (𝓝 (-(1 / 2))) := by
  have hpos : ∀ k : ℕ, 0 < 2 + (k : ℝ) := fun k => by positivity
  have hinf : Tendsto (fun k : ℕ => 2 + (k : ℝ)) atTop atTop :=
    cv_infty_ge (fun k => 1 + (k : ℝ)) _ (fun k => by linarith) ImproperCv1.cv_infty_1_INR
  refine zeta_zero_unconditional _ (fun k => inv_pos.2 (hpos k)) (fun k => ?_)
    hinf.inv_tendsto_atTop (fun k => by have := inv_pos.2 (hpos k); linarith)
  exact inv_lt_one_of_one_lt₀ (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith)

end TDLean.Spectral.GammaContinuity
