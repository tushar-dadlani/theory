/-
  TDLean.Spectral.GammaReal

  ORACLE: spectral-theory/GammaReal.v

  WHAT IS PROVED. All 14 Rocq lemmas/theorems and the definitions `gnk`, `gnear`, `gtk`,
  `gtail`, `mellin`, `Gam` (the two `{I | …}` definitions `gnear_sig`, `gtail_sig` become
  existence theorems). The two-parameter Mellin integral `∫₀^∞ t^{a−1} e^{−ct} dt` is split at
  `t = 1`: the near-0 piece converges for `a > 0` because `∫_ε¹ t^{a−1} e^{−ct} ≤ 1/a`
  (`gnear_bound`, from `rpow_pint`), the tail (clamped integrand `gtk`) because
  `e^{−ct} ≤ (k+1)^{k+1} c^{−(k+1)} t^{−(k+1)}` (`exp_c_decay_power`, `gtk_dom`);
  `Gam a = mellin a 1 ≥ 0` (`Gam_nonneg`).

  TRANSCRIPTION. Rocq's `Rpower t (a−1)` is `rpow` (`gnk_coq_eq` for `t > 0`; Rocq's `Rpower`
  is `1` for `t ≤ 0`, so `gnk_nonneg` is stated for the literal `gnk_coq`, which is positive
  everywhere, and `gnk_nonneg'` for `gnk` on `t ≥ 0`). `Riemann_integrable` witnesses become
  interval integrability; `ImproperCv0`/`ImproperCv1` are the repository's (limits of
  `∫_ε¹`, `∫₁^A`). Rocq's `gnear := proj1_sig gnear_sig` is here the Lebesgue integral
  `∫_{(0,1]} gnk a c` and `gtail` is `∫_{(1,∞)} gtk a c` (the improper limits are unique, so
  these are the same numbers; `gnear_spec`, `gtail_spec` are the Rocq properties). The proof
  arguments `Ha Hc` of `gnear`, `gtail`, `mellin`, `Gam` are dropped (Lean's are total).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `mellin_eq_integral`: `mellin a c = ∫_{(0,∞)} t^{a−1} e^{−ct} dt` (`a, c > 0`);
  * `mellin_eq_Gamma`: `mellin a c = (1/c)^a Γ(a)`; **`Gam_eq_Gamma`: `Gam a = Real.Gamma a`**.

  FINDINGS. All true as stated, none vacuous. `Gam_nonneg` is weaker than the truth:
  `Γ(a) > 0` for `a > 0` (`Gam_pos`). The nonnegativity results hold with no hypotheses
  (`gnear_pos`, `gtail_pos`, `Gam_nonneg` here take none); `gnear_bound` needs only `c ≥ 0`.
  As the header says, no value of `Γ` is computed in Rocq; here `Gam = Γ` exactly.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.MellinElem
import TDLean.Spectral.MellinTail
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.RpowerZero
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.JacobiTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace TDLean.Spectral.GammaReal

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff ImproperCv1_of_integrableOn)
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff ImproperCv0_of_integrableOn rint01
  rint01_of_mem)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp eker eker_pos
  cont_eker eker_int)

/-! ## A. the near-0 piece `∫₀¹ t^{a−1} e^{−ct} dt` -/

/-- ORACLE: spectral-theory/GammaReal.v : gnk. `t^{a−1} e^{−ct}` (mathlib's `rpow`). -/
noncomputable def gnk (a c t : ℝ) : ℝ := t ^ (a - 1) * exp (-(c * t))

/-- The literal Rocq `gnk`, with Rocq's `Rpower` (`= 1` for `t ≤ 0`). -/
noncomputable def gnk_coq (a c t : ℝ) : ℝ := CoqReals.Rpower t (a - 1) * exp (-(c * t))

/-- Bridge: `gnk_coq = gnk` on `t > 0`. -/
theorem gnk_coq_eq (a c : ℝ) {t : ℝ} (ht : 0 < t) : gnk_coq a c t = gnk a c t := by
  rw [gnk_coq, CoqReals.Rpower_eq_rpow ht, gnk]

/-- ORACLE: spectral-theory/GammaReal.v : cont_gnk. -/
theorem cont_gnk (a c t : ℝ) (ht : 0 < t) : ContinuousAt (gnk a c) t :=
  (Real.continuousAt_rpow_const t (a - 1) (Or.inl ht.ne')).mul
    (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt

theorem continuousOn_gnk (a c : ℝ) : ContinuousOn (gnk a c) (Ioi 0) := fun t ht =>
  (cont_gnk a c t ht).continuousWithinAt

/-- ORACLE: spectral-theory/GammaReal.v : Hf_near.
(Rocq: `Riemann_integrable` on `[x, y]`; here interval integrability.) -/
theorem Hf_near (a c x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (gnk a c) volume x y :=
  ((continuousOn_gnk a c).mono fun t ht => by
    rw [uIcc_of_le hxy] at ht; exact hx.trans_le ht.1).intervalIntegrable

/-- ORACLE: spectral-theory/GammaReal.v : rpow_ri. -/
theorem rpow_ri (a x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le hxy] at ht
  exact (Real.continuousAt_rpow_const t (a - 1)
    (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt

/-- ORACLE: spectral-theory/GammaReal.v : rpow_pint.
`∫ₓ¹ t^{a−1} dt = a⁻¹ · 1^a − a⁻¹ · x^a` for `a ≠ 0`, `0 < x ≤ 1`. -/
theorem rpow_pint (a x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (ha : a ≠ 0) :
    ∫ t in x..1, t ^ (a - 1) = a⁻¹ * (1 : ℝ) ^ a - a⁻¹ * x ^ a := by
  have h0 : (0 : ℝ) ∉ [[x, 1]] := by
    rw [uIcc_of_le hx1]; exact fun h => absurd h.1 (not_le.2 hx)
  rw [integral_rpow (Or.inr ⟨fun h => ha (by linarith), h0⟩), sub_add_cancel]
  ring

/-- ORACLE: spectral-theory/GammaReal.v : gnear_bound.
`∫_x¹ t^{a−1} e^{−ct} dt ≤ 1/a`, uniformly in `c` (only `c ≥ 0` is used). -/
theorem gnear_bound (a c x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (ha : 0 < a) (hc : 0 < c) :
    rint01 (gnk a c) x ≤ a⁻¹ := by
  rw [rint01_of_mem _ hx hx1]
  calc ∫ t in x..1, gnk a c t ≤ ∫ t in x..1, t ^ (a - 1) := by
        refine intervalIntegral.integral_mono_on hx1 (Hf_near a c x 1 hx hx1)
          (rpow_ri a x 1 hx hx1) fun t ht => ?_
        have ht0 : 0 < t := hx.trans_le ht.1
        have he : exp (-(c * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
        calc gnk a c t ≤ t ^ (a - 1) * 1 :=
              mul_le_mul_of_nonneg_left he (rpow_nonneg ht0.le _)
          _ = t ^ (a - 1) := mul_one _
    _ = a⁻¹ * (1 : ℝ) ^ a - a⁻¹ * x ^ a := rpow_pint a x hx hx1 ha.ne'
    _ ≤ a⁻¹ := by
        have : 0 ≤ a⁻¹ * x ^ a := mul_nonneg (inv_nonneg.2 ha.le) (rpow_nonneg hx.le _)
        rw [one_rpow, mul_one]; linarith

/-- ORACLE: spectral-theory/GammaReal.v : gnk_nonneg.
For the literal Rocq integrand (Rocq's `Rpower` is positive everywhere). -/
theorem gnk_nonneg (a c t : ℝ) : 0 ≤ gnk_coq a c t :=
  mul_nonneg (exp_pos _).le (exp_pos _).le

/-- `gnk_nonneg` for the `rpow` integrand, on `t ≥ 0`. -/
theorem gnk_nonneg' (a c : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gnk a c t :=
  mul_nonneg (rpow_nonneg ht _) (exp_pos _).le

/-- `t^{a−1} e^{−ct}` is Lebesgue integrable on `(0, 1]` for `a > 0`, `c ≥ 0`. -/
theorem integrableOn_gnk_Ioc (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (gnk a c) (Ioc 0 1) := by
  have hdom : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1
  refine Integrable.mono' hdom
    (((continuousOn_gnk a c).mono fun t ht => ht.1).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (gnk_nonneg' a c ht.1.le)]
  have he : exp (-(c * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
  calc gnk a c t ≤ t ^ (a - 1) * 1 := mul_le_mul_of_nonneg_left he (rpow_nonneg ht.1.le _)
    _ = t ^ (a - 1) := mul_one _

/-- ORACLE: spectral-theory/GammaReal.v : gnear_sig.
`∫₀¹ t^{a−1} e^{−ct} dt` converges (as `lim_{ε→0⁺} ∫_ε¹`) for `a, c > 0`. -/
theorem gnear_sig (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : ∃ I, ImproperCv0 (gnk a c) I :=
  ⟨_, (ImproperCv0_iff _ _).2 (ImproperCv0_of_integrableOn (integrableOn_gnk_Ioc a c ha hc.le))⟩

/-- ORACLE: spectral-theory/GammaReal.v : gnear.
The near-0 piece `∫_{(0,1]} t^{a−1} e^{−ct} dt` (Lebesgue; no proof arguments). -/
noncomputable def gnear (a c : ℝ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, gnk a c t

/-- `gnear a c` is the improper value `lim_{ε→0⁺} ∫_ε¹ gnk a c` (Rocq's `proj2_sig`). -/
theorem gnear_spec (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) : ImproperCv0 (gnk a c) (gnear a c) :=
  (ImproperCv0_iff _ _).2 (ImproperCv0_of_integrableOn (integrableOn_gnk_Ioc a c ha hc))

/-! ## B. the tail `∫₁^∞ t^{a−1} e^{−ct} dt` -/

/-- ORACLE: spectral-theory/GammaReal.v : exp_c_decay_power.
`e^{−ct} ≤ (k+1)^{k+1} / c^{k+1} · t^{−(k+1)}` for `c > 0`, `t ≥ 1`. -/
theorem exp_c_decay_power (c : ℝ) (k : ℕ) (t : ℝ) (hc : 0 < c) (ht : 1 ≤ t) :
    exp (-(c * t)) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) / c ^ (k + 1) * t ^ (-((k + 1 : ℕ) : ℝ)) := by
  have ht0 : 0 < t := by linarith
  set Q : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1) with hQ
  set P : ℝ := (c * t) ^ (k + 1) with hP
  have hQ0 : 0 < Q := by positivity
  have hP0 : 0 < P := by positivity
  have hlb : P / Q ≤ exp (c * t) := by
    have := GammaFunction.exp_lb2 k (c * t) (by positivity)
    simpa [hP, hQ] using this
  have hinv : exp (-(c * t)) ≤ Q / P := by
    rw [exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) hlb
  refine hinv.trans (le_of_eq ?_)
  rw [rpow_neg ht0.le, rpow_natCast, hP, mul_pow]
  field_simp

/-- ORACLE: spectral-theory/GammaReal.v : gtk.
The clamped tail integrand `max(1,u)^{a−1} e^{−c max(1,u)}`. -/
noncomputable def gtk (a c u : ℝ) : ℝ := clamp u ^ (a - 1) * exp (-(c * clamp u))

/-- Bridge: Rocq's `Rpower` form is `gtk` (the base `max 1 u` is positive). -/
theorem gtk_eq_coq (a c u : ℝ) :
    CoqReals.Rpower (clamp u) (a - 1) * exp (-(c * clamp u)) = gtk a c u := by
  rw [CoqReals.Rpower_eq_rpow (clamp_pos u), gtk]

/-- ORACLE: spectral-theory/GammaReal.v : cont_gtk. -/
theorem cont_gtk (a c : ℝ) : Continuous (gtk a c) :=
  (cont_eker (a - 1)).mul (continuous_exp.comp (continuous_const.mul cont_clamp).neg)

/-- ORACLE: spectral-theory/GammaReal.v : gtk_int.
(Rocq: Riemann integrable on every interval; here interval integrability.) -/
theorem gtk_int (a c x y : ℝ) : IntervalIntegrable (gtk a c) volume x y :=
  (cont_gtk a c).intervalIntegrable x y

/-- ORACLE: spectral-theory/GammaReal.v : gtk_nonneg. -/
theorem gtk_nonneg (a c u : ℝ) : 0 ≤ gtk a c u :=
  mul_nonneg (rpow_nonneg (clamp_pos u).le _) (exp_pos _).le

/-- ORACLE: spectral-theory/GammaReal.v : gtk_dom. -/
theorem gtk_dom (a c : ℝ) (n : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ t, 1 ≤ t → exp (-(c * t)) ≤ C * t ^ (-((n + 1 : ℕ) : ℝ))) (u : ℝ)
    (hu : 1 ≤ u) : gtk a c u ≤ C * eker (a - 1 - ((n + 1 : ℕ) : ℝ)) u := by
  have hu0 : 0 < u := by linarith
  rw [gtk, eker, clamp_id u hu, sub_eq_add_neg (a - 1), rpow_add hu0]
  calc u ^ (a - 1) * exp (-(c * u)) ≤ u ^ (a - 1) * (C * u ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbound u hu) (rpow_nonneg hu0.le _)
    _ = C * (u ^ (a - 1) * u ^ (-((n + 1 : ℕ) : ℝ))) := by ring

/-- `gtk a c` is Lebesgue integrable on `(1, ∞)` for `c > 0` (every real `a`). -/
theorem integrableOn_gtk (a c : ℝ) (hc : 0 < c) : IntegrableOn (gtk a c) (Ioi 1) := by
  obtain ⟨n, hn⟩ := MellinTail.nat_gt a
  set b := a - 1 - ((n + 1 : ℕ) : ℝ) with hb_def
  have hb : b < -1 := by rw [hb_def]; linarith
  set C : ℝ := ((n + 1 : ℕ) : ℝ) ^ (n + 1) / c ^ (n + 1)
  have hC0 : 0 ≤ C := by positivity
  have hE : IntegrableOn (eker b) (Ioi 1) :=
    ((ImproperCv1.ImproperCv1_iff_integral_Ioi (fun x y => eker_int b x y)
      (fun x _ => (eker_pos b x).le) _).1 (MellinElem.eker_improper b hb)).1
  refine Integrable.mono' (hE.const_mul C) (cont_gtk a c).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (gtk_nonneg a c x)]
  exact gtk_dom a c n C hC0 (fun t ht => exp_c_decay_power c n t hc ht) x (le_of_lt hx)

/-- ORACLE: spectral-theory/GammaReal.v : gtail_sig.
`∫₁^∞ t^{a−1} e^{−ct} dt` converges for `c > 0`, every real `a`. -/
theorem gtail_sig (a c : ℝ) (hc : 0 < c) : ∃ I, ImproperCv1 (gtk a c) I :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_gtk a c hc)⟩

/-- ORACLE: spectral-theory/GammaReal.v : gtail.
The tail `∫_{(1,∞)} gtk a c` (Lebesgue; no proof argument). -/
noncomputable def gtail (a c : ℝ) : ℝ := ∫ u in Ioi (1 : ℝ), gtk a c u

/-- `gtail a c` is the improper value `lim_{A→∞} ∫₁^A gtk a c` (Rocq's `proj2_sig`). -/
theorem gtail_spec (a c : ℝ) (hc : 0 < c) : ImproperCv1 (gtk a c) (gtail a c) :=
  ImproperCv1_of_integrableOn (integrableOn_gtk a c hc)

/-! ## C. `Γ` and the two-parameter Mellin integral -/

/-- ORACLE: spectral-theory/GammaReal.v : mellin. `∫₀^∞ t^{a−1} e^{−ct} dt`, split at `1`. -/
noncomputable def mellin (a c : ℝ) : ℝ := gnear a c + gtail a c

/-- ORACLE: spectral-theory/GammaReal.v : Gam. `Γ(a) = mellin a 1`. -/
noncomputable def Gam (a : ℝ) : ℝ := mellin a 1

/-- ORACLE: spectral-theory/GammaReal.v : gnear_pos. (No hypothesis is needed.) -/
theorem gnear_pos (a c : ℝ) : 0 ≤ gnear a c :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht => gnk_nonneg' a c ht.1.le

/-- ORACLE: spectral-theory/GammaReal.v : gtail_pos. (No hypothesis is needed.) -/
theorem gtail_pos (a c : ℝ) : 0 ≤ gtail a c :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => gtk_nonneg a c u

/-- ORACLE: spectral-theory/GammaReal.v : Gam_nonneg.
`Γ(a) ≥ 0` (Rocq assumes `a > 0`; not needed here). The truth is `Γ(a) > 0`: `Gam_pos`. -/
theorem Gam_nonneg (a : ℝ) : 0 ≤ Gam a :=
  add_nonneg (gnear_pos a 1) (gtail_pos a 1)

/-! ## mathlib: `mellin a c = (1/c)^a Γ(a)`, `Gam = Real.Gamma` -/

/-- The tail piece is `∫_{(1,∞)} t^{a−1} e^{−ct}` (no clamp). -/
theorem gtail_eq (a c : ℝ) : gtail a c = ∫ t in Ioi (1 : ℝ), gnk a c t :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    simp only [gtk, gnk, clamp_id t (le_of_lt ht)]

/-- `mellin a c = ∫_{(0,∞)} t^{a−1} e^{−ct} dt` for `a, c > 0`. -/
theorem mellin_eq_integral (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    mellin a c = ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * exp (-(c * t)) := by
  have h2 : IntegrableOn (gnk a c) (Ioi 1) :=
    (integrableOn_gtk a c hc).congr_fun (fun t ht => by
      simp only [gtk, gnk, clamp_id t (le_of_lt ht)]) measurableSet_Ioi
  rw [mellin, gnear, gtail_eq, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (integrableOn_gnk_Ioc a c ha hc.le) h2, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rfl

/-- **`mellin a c = (1/c)^a Γ(a)`** (mathlib's `Real.Gamma`). -/
theorem mellin_eq_Gamma (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    mellin a c = (1 / c) ^ a * Real.Gamma a := by
  rw [mellin_eq_integral a c ha hc, integral_rpow_mul_exp_neg_mul_Ioi ha hc]

/-- **`Gam a = Real.Gamma a`** for `a > 0`. -/
theorem Gam_eq_Gamma (a : ℝ) (ha : 0 < a) : Gam a = Real.Gamma a := by
  rw [Gam, mellin_eq_Gamma a 1 ha one_pos, div_one, one_rpow, one_mul]

/-- The honest form of `Gam_nonneg`: `Γ(a) > 0` for `a > 0`. -/
theorem Gam_pos (a : ℝ) (ha : 0 < a) : 0 < Gam a := by
  rw [Gam_eq_Gamma a ha]; exact Real.Gamma_pos_of_pos ha

end TDLean.Spectral.GammaReal
