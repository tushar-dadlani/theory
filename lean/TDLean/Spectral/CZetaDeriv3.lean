/-
  TDLean.Spectral.CZetaDeriv3

  ORACLE: spectral-theory/CZetaDeriv3.v

  WHAT IS PROVED. All fifteen Rocq results (and the definitions `ddsGC`, `ddsk`, `dbound1`).
  * The first-order knot: `∂ₜ dsGC s t = dsk s t` for `t > 0`, `s ≠ 1` (`dsGC_cancel`,
    `dd_eq_1`, `base_deriv_dsGC_Re`, `base_deriv_dsGC_Im`; the complex form is
    `dsGC_hasDerivAt`), `dsGC`, `dsk` from `CZetaDeriv2`.
  * `∂ₜ dsk s t = ddsk s t` (`Re_dsk_deriv`, `Im_dsk_deriv`; complex `dsk_hasDerivAt`) and
    `‖ddsk s t‖ ≤ (1 + log t ‖s‖) t^{−Re s − 1}` for `t ≥ 1` (`Cmod_ddsk`, an equality before
    the triangle inequality).
  * With `dbound1 s n = (1 + log(n+2) ‖s‖)(n+1)^{−Re s−1}`: `|Re dgtermC|, |Im dgtermC| ≤
    dbound1`, `‖dgtermC‖ ≤ 2 dbound1` for `Re s ≥ 0`, `s ≠ 1` (`Re_dgtermC_bound`,
    `Im_dgtermC_bound`, `Cmod_dgtermC_bound`); `Σ dbound1 s n` converges for `Re s > 0`
    (`dbound1_sum_cv`, with `Rpower_ge_1`), so `Σ dgtermC s n` converges (`dgtermC_cv`).
  `Re_Copp`, `Im_Copp` are `Complex.neg_re`, `neg_im`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `derivable_pt_lim = HasDerivAt`; Rocq `ln`, `Rpower`
  are `Real.log`, `rpow` on positive arguments (`dbound1_coq`). The two `MVT_cor2` passes are
  one mean-value inequality for the complex function
  (`norm_image_sub_le_of_norm_deriv_le_segment'`), as in `CZetaTerm2`. Beyond Rocq, the limit
  of `dgtermC_cv` is named: `dgtermC s n = deriv (TDLean.Zeta.zetaDiff · n) s`
  (`CZetaDeriv2.deriv_zetaDiff_eq_dgtermC`), and termwise differentiation gives
  `HasSum (dgtermC s) (deriv TDLean.Zeta.zetaDiffSum s)` (`hasSum_dgtermC`), hence for the
  repository's continuation `ζ = TDLean.Zeta.zetaCont`:
  `ζ'(s) = −1/(s−1)² + Σ dgtermC s n` on `Re s > 0`, `s ≠ 1` (`deriv_zetaCont`) — the
  first-derivative companion of `CZetaDeriv4.deriv_deriv_zetaCont`.

  FINDINGS. All true as stated. The factor `2` in `Cmod_dgtermC_bound` is an artefact of
  bounding `Re` and `Im` separately: `‖dgtermC s n‖ ≤ dbound1 s n` (`norm_dgtermC_le`). The
  header's "needed for zetaC_holo": the repository proves holomorphy of `zetaCont` directly
  (`TDLean.Zeta.differentiableAt_zetaCont`). Axioms: the standard three.
-/
import TDLean.Spectral.CZetaDeriv2
import TDLean.Spectral.CZetaDeriv4

namespace TDLean.Spectral.CZetaDeriv3

open Complex Finset Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase TDLean.Spectral.CBaseDeriv TDLean.Spectral.CBaseDeriv2
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZetaTerm2 TDLean.Spectral.CZetaDeriv2

/-! ## Part 1: the first-order knot `∂ₜ dsGC = dsk` -/

/-- ORACLE: spectral-theory/CZetaDeriv3.v : dsGC_cancel. -/
theorem dsGC_cancel (Q onems : ℂ) (a : ℝ) (h : onems ≠ 0) :
    (((-1 : ℝ) : ℂ) * (Q * onems⁻¹) + ((-a : ℝ) : ℂ) * (onems * Q * onems⁻¹))
      + (((0 : ℝ) : ℂ) * (Q * (onems⁻¹ * onems⁻¹))
        + ((1 : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * onems⁻¹)))
      = -1 * ((a : ℂ) * Q) := by
  push_cast
  field_simp
  ring

/-- Transcription of `ddsGC`, the raw base derivative of `dsGC`. -/
noncomputable def ddsGC (s : ℂ) (t : ℝ) : ℂ :=
  (((-t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * (1 - s)⁻¹)
      + ((-ln t : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * (1 - s)⁻¹))
    + (((0 : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹))
      + ((1 : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * (1 - s)⁻¹)))

/-- ORACLE: spectral-theory/CZetaDeriv3.v : dd_eq_1. -/
theorem dd_eq_1 (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) : ddsGC s t = dsk s t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hP1 : Cpw t (1 - s - 1) = Cpw t (-s) := by congr 1; ring
  rw [ddsGC, dsk, hP1, Cpw_onems s t ht]
  push_cast
  field_simp
  ring

/-- The complex base derivative of `dsGC`, before collapsing. -/
theorem dsGC_hasDerivAt_raw (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (dsGC s) (ddsGC s t) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  have h1 := base_deriv_term (fun u => -ln u) (-t⁻¹) ((1 - s)⁻¹) s t ht hl.neg
  have h2 := base_deriv_term (fun _ => 1) 0 ((1 - s)⁻¹ * (1 - s)⁻¹) s t ht
    (hasDerivAt_const t 1)
  convert h1.add h2 using 1
  funext u; simp [dsGC]

/-- The knot as one complex derivative: `∂ₜ dsGC s t = dsk s t` (`t > 0`, `s ≠ 1`). -/
theorem dsGC_hasDerivAt (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (dsGC s) (dsk s t) t := by
  rw [← dd_eq_1 s t ht hs]; exact dsGC_hasDerivAt_raw s t ht

/-- ORACLE: spectral-theory/CZetaDeriv3.v : base_deriv_dsGC_Re. -/
theorem base_deriv_dsGC_Re (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (dsGC s u).re) (dsk s t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (dsGC_hasDerivAt s t ht hs)
  simpa using this

/-- ORACLE: spectral-theory/CZetaDeriv3.v : base_deriv_dsGC_Im. -/
theorem base_deriv_dsGC_Im (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (dsGC s u).im) (dsk s t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (dsGC_hasDerivAt s t ht hs)
  simpa using this

/-! ## Part 2: the base derivative of `dsk` and its modulus bound -/

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Re_Copp. -/
theorem Re_Copp (c : ℂ) : (-c).re = -c.re := neg_re c

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Im_Copp. -/
theorem Im_Copp (c : ℂ) : (-c).im = -c.im := neg_im c

/-- Transcription of `ddsk`: `−(t⁻¹ t^{−s} + log t · (−s) t^{−s−1})`. -/
noncomputable def ddsk (s : ℂ) (t : ℝ) : ℂ :=
  -(((t⁻¹ : ℝ) : ℂ) * Cpw t (-s) + ((ln t : ℝ) : ℂ) * (-s * Cpw t (-s - 1)))

theorem dsk_hasDerivAt (s : ℂ) (t : ℝ) (ht : 0 < t) : HasDerivAt (dsk s) (ddsk s t) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  have h := (hl.ofReal_comp.mul (Cpw_hasDerivAt t (-s) ht)).const_mul (-1 : ℂ)
  convert h using 1
  simp only [ddsk]; ring

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Re_dsk_deriv. -/
theorem Re_dsk_deriv (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (dsk s u).re) (ddsk s t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (dsk_hasDerivAt s t ht)
  simpa using this

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Im_dsk_deriv. -/
theorem Im_dsk_deriv (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (dsk s u).im) (ddsk s t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (dsk_hasDerivAt s t ht)
  simpa using this

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Cmod_ddsk. -/
theorem Cmod_ddsk (s : ℂ) (t : ℝ) (ht : 1 ≤ t) :
    ‖ddsk s t‖ ≤ (1 + ln t * ‖s‖) * Rpower t (-s.re - 1) := by
  have htp : 0 < t := by linarith
  have hln : 0 ≤ ln t := by rw [ln_of_pos htp]; exact Real.log_nonneg ht
  have h1 : ‖((t⁻¹ : ℝ) : ℂ) * Cpw t (-s)‖ = Rpower t (-s.re - 1) := by
    rw [norm_mul, Cpw_mod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp),
      neg_re, mul_comm, Rpower_pred _ _ htp]
  have h2 : ‖((ln t : ℝ) : ℂ) * (-s * Cpw t (-s - 1))‖ = ln t * ‖s‖ * Rpower t (-s.re - 1) := by
    rw [norm_mul, Cmod_wCpw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hln, norm_neg,
      neg_re]
    ring
  rw [ddsk, norm_neg]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [h1, h2]; ring

/-! ## Part 3: the first-order bound on `dgtermC` -/

/-- ORACLE (definition): spectral-theory/CZetaDeriv3.v : dbound1.
`(1 + log(n+2) ‖s‖) (n+1)^{−Re s−1}`. -/
noncomputable def dbound1 (s : ℂ) (n : ℕ) : ℝ :=
  (1 + Real.log ((n : ℝ) + 2) * ‖s‖) * ((n : ℝ) + 1) ^ (-s.re - 1)

/-- `dbound1` with Rocq's `ln`, `Rpower`. -/
theorem dbound1_coq (s : ℂ) (n : ℕ) :
    dbound1 s n = (1 + ln ((n : ℝ) + 2) * ‖s‖) * Rpower ((n : ℝ) + 1) (-s.re - 1) := by
  rw [dbound1, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

theorem dbound1_nonneg (s : ℂ) (n : ℕ) : 0 ≤ dbound1 s n := by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  rw [dbound1]; positivity

/-- `‖ddsk s z‖ ≤ dbound1 s n` on `[n+1, n+2]` (`Re s ≥ 0`). -/
theorem ddsk_bound_Icc (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (z : ℝ)
    (hza : (n : ℝ) + 1 ≤ z) (hzb : z ≤ (n : ℝ) + 2) : ‖ddsk s z‖ ≤ dbound1 s n := by
  have ha1 := d2_Ha1 n
  have hz1 : 1 ≤ z := ha1.trans hza
  have hzpos : 0 < z := by linarith
  have hlz0 : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hlzb : Real.log z ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hzpos hzb
  refine (Cmod_ddsk s z hz1).trans ?_
  rw [ln_of_pos hzpos, Rpower_eq_rpow hzpos, dbound1]
  apply mul_le_mul _ _ (by positivity)
    (by have := hlz0.trans hlzb; positivity)
  · nlinarith [norm_nonneg s]
  · have := Rpow_negexp_anti ((n : ℝ) + 1) z (s.re + 1) (d2_Ha n) hza (by linarith)
    rwa [show -(s.re + 1) = -s.re - 1 by ring] at this

/-- Sharp form of the Rocq bounds: `‖dgtermC s n‖ ≤ dbound1 s n` (`Re s ≥ 0`, `s ≠ 1`). -/
theorem norm_dgtermC_le (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖dgtermC s n‖ ≤ dbound1 s n := by
  set a : ℝ := (n : ℝ) + 1
  set b : ℝ := (n : ℝ) + 2
  have ha : 0 < a := d2_Ha n
  have hab : a ≤ b := (d2_Hab n).le
  set φ : ℝ → ℂ := fun t => dsGC s t - (t : ℂ) * dsk s a
  have hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (dsk s t - dsk s a) t := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have := (dsGC_hasDerivAt s t htp hs1).sub
      ((hasDerivAt_id t).ofReal_comp.mul_const (dsk s a))
    simpa using this
  have hk : ∀ t ∈ Set.Icc a b, ‖dsk s t - dsk s a‖ ≤ dbound1 s n * (t - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := ddsk s) ?_ ?_
    · intro t ht
      exact (dsk_hasDerivAt s t (lt_of_lt_of_le ha ht.1)).hasDerivWithinAt
    · intro t ht
      exact ddsk_bound_Icc s n hs0 t ht.1 (le_trans ht.2.le le_rfl)
  have hk1 : ∀ t ∈ Set.Ico a b, ‖dsk s t - dsk s a‖ ≤ dbound1 s n := by
    intro t ht
    refine (hk t ⟨ht.1, ht.2.le⟩).trans ?_
    have h0 := dbound1_nonneg s n
    have : t - a ≤ 1 := by simp only [a, b] at ht ⊢; linarith [ht.2]
    nlinarith [ht.1]
  have hmvi := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hφ t ht).hasDerivWithinAt) hk1 b ⟨hab, le_rfl⟩
  have e : φ b - φ a = -dgtermC s n := by
    simp only [φ, dgtermC, a, b]; push_cast; ring
  rw [e, norm_neg, show b - a = 1 by simp [a, b]; ring, mul_one] at hmvi
  exact hmvi

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Re_dgtermC_bound. -/
theorem Re_dgtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(dgtermC s n).re| ≤ dbound1 s n :=
  (abs_re_le_norm _).trans (norm_dgtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Im_dgtermC_bound. -/
theorem Im_dgtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(dgtermC s n).im| ≤ dbound1 s n :=
  (abs_im_le_norm _).trans (norm_dgtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Cmod_dgtermC_bound. (Sharp: `norm_dgtermC_le`.) -/
theorem Cmod_dgtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖dgtermC s n‖ ≤ 2 * dbound1 s n := by
  linarith [norm_dgtermC_le s n hs0 hs1, dbound1_nonneg s n]

/-! ## Part 4: summability of `dbound1`, hence `dgtermC_cv` -/

/-- ORACLE: spectral-theory/CZetaDeriv3.v : Rpower_ge_1. -/
theorem Rpower_ge_1 (x a : ℝ) (hx : 1 ≤ x) (ha : 0 ≤ a) : 1 ≤ Rpower x a := by
  rw [Rpower_eq_rpow (by linarith)]; exact Real.one_le_rpow hx ha

/-- `dbound1 s` is summable for `Re s > 0`. -/
theorem summable_dbound1 (s : ℂ) (hs : 0 < s.re) : Summable (dbound1 s) := by
  set c := s.re / 2
  set K : ℝ := 1 + ‖s‖ * (2 / s.re)
  refine Summable.of_nonneg_of_le (dbound1_nonneg s) (fun n => ?_)
    ((summable_lnpow_pseries c (s.re + 1) (by positivity) (by simp only [c]; linarith)).mul_left
      K)
  set b : ℝ := (n : ℝ) + 2
  have hb1 : 1 ≤ b := by simp only [b]; linarith [n.cast_nonneg (α := ℝ)]
  have H1 : 1 ≤ b ^ c := Real.one_le_rpow hb1 (by positivity)
  have hln : Real.log b ≤ 2 / s.re * b ^ c := by
    have := ln_le_rpow c b (by positivity) hb1
    rwa [show c⁻¹ = 2 / s.re by simp only [c]; field_simp] at this
  have hpow : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 1) := by positivity
  rw [dbound1, show -(s.re + 1) = -s.re - 1 by ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hpow
  have := mul_le_mul_of_nonneg_left hln (norm_nonneg s)
  simp only [K]; nlinarith [norm_nonneg s]

/-- ORACLE: spectral-theory/CZetaDeriv3.v : dbound1_sum_cv. -/
theorem dbound1_sum_cv (s : ℂ) (hs : 0 < s.re) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), dbound1 s n) atTop (𝓝 T) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2 (summable_dbound1 s hs).hasSum.tendsto_sum_nat⟩

/-- `∑ dgtermC s n` converges absolutely for `Re s > 0`, `s ≠ 1`. -/
theorem summable_dgtermC (s : ℂ) (hs : 0 < s.re) (hs1 : 1 - s ≠ 0) : Summable (dgtermC s) :=
  Summable.of_norm_bounded (summable_dbound1 s hs) (fun n => norm_dgtermC_le s n hs.le hs1)

/-- ORACLE: spectral-theory/CZetaDeriv3.v : dgtermC_cv.
The derivative series `D = ∑ dgtermC s n` converges on `Re s > 0`, `s ≠ 1`. -/
theorem dgtermC_cv (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    ∃ D, CSeries.Cseries_cv (dgtermC s) D :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_dgtermC s hs0 hs1).hasSum⟩

/-! ## Beyond Rocq: the limit is `(zetaDiffSum)'`, and `ζ'` as a series -/

open TDLean.Zeta in
/-- Termwise: on `Re s > 0` the derivatives of the partial sums of `zetaDiff` tend to the
derivative of `zetaDiffSum` (Weierstrass, as in `CZetaDeriv4`). -/
theorem tendsto_deriv_partial {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N => ∑ n ∈ range N, deriv (fun w => zetaDiff w n) s) atTop
      (𝓝 (deriv zetaDiffSum s)) := by
  set σ : ℝ := s.re / 2
  have hσ : 0 < σ := by positivity
  set ρ : ℝ := min σ 1
  have hρ : 0 < ρ := lt_min hσ one_pos
  set B := Metric.ball s ρ
  have hB : IsOpen B := Metric.isOpen_ball
  have hsB : s ∈ B := Metric.mem_ball_self hρ
  have hdist : ∀ w ∈ B, ‖w - s‖ < ρ := fun w hw => by
    rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hre : ∀ w ∈ B, σ < w.re := by
    intro w hw
    have h2 : |(w - s).re| ≤ ‖w - s‖ := Complex.abs_re_le_norm _
    have h3 : ρ ≤ σ := min_le_left _ _
    rw [sub_re] at h2
    have := (abs_lt.mp (h2.trans_lt (hdist w hw))).1
    simp only [σ] at h3 ⊢; linarith
  have hnorm : ∀ w ∈ B, ‖w‖ ≤ ‖s‖ + 1 := by
    intro w hw
    have h3 : ρ ≤ 1 := min_le_right _ _
    calc ‖w‖ = ‖s + (w - s)‖ := by ring_nf
      _ ≤ ‖s‖ + ‖w - s‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 1 := by linarith [hdist w hw]
  have hbd : ∀ (n : ℕ), ∀ w ∈ B, ‖zetaDiff w n‖ ≤ (‖s‖ + 1) * ((n : ℝ) + 1) ^ (-σ - 1) := by
    intro n w hw
    have hw0 : 0 < w.re := hσ.trans (hre w hw)
    calc _ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) := norm_zetaDiff_le hw0 n
      _ ≤ _ := mul_le_mul (hnorm w hw)
          (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [hre w hw]))
          (by positivity) (by positivity)
  have hsum : Summable fun n : ℕ => (‖s‖ + 1) * ((n : ℝ) + 1) ^ (-σ - 1) :=
    (summable_rpow_shift hσ).mul_left _
  have hU : TendstoUniformlyOn (fun N w => ∑ n ∈ range N, zetaDiff w n) zetaDiffSum atTop B :=
    tendstoUniformlyOn_tsum_nat hsum hbd
  have hdiffn : ∀ n, DifferentiableOn ℂ (fun w => zetaDiff w n) B := fun n w hw =>
    (differentiableAt_zetaDiff n (hσ.trans (hre w hw))).differentiableWithinAt
  have hF : ∀ N, DifferentiableOn ℂ (fun w => ∑ n ∈ range N, zetaDiff w n) B := fun N =>
    DifferentiableOn.fun_sum fun n _ => hdiffn n
  have h1 := hU.tendstoLocallyUniformlyOn.deriv (Eventually.of_forall hF) hB
  have h3 := h1.tendsto_at hsB
  refine h3.congr fun N => ?_
  simp only [Function.comp]
  exact deriv_fun_sum fun n _ => (hdiffn n).differentiableAt (hB.mem_nhds hsB)

/-- The limit of `dgtermC_cv`, named: `∑ dgtermC s n = (zetaDiffSum)'(s)`
(`Re s > 0`, `s ≠ 1`). -/
theorem hasSum_dgtermC (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    HasSum (dgtermC s) (deriv TDLean.Zeta.zetaDiffSum s) := by
  rw [(summable_dgtermC s hs0 hs1).hasSum_iff_tendsto_nat]
  refine (tendsto_deriv_partial hs0).congr fun N => ?_
  exact sum_congr rfl fun n _ => deriv_zetaDiff_eq_dgtermC s n hs1

/-- `ζ'(s) = −1/(s−1)² + ∑ dgtermC s n` for the repository's continuation
`TDLean.Zeta.zetaCont`, on `Re s > 0`, `s ≠ 1`. -/
theorem deriv_zetaCont (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    deriv TDLean.Zeta.zetaCont s = -((s - 1) ^ 2)⁻¹ + ∑' n, dgtermC s n := by
  rw [(hasSum_dgtermC s hs0 hs1).tsum_eq]
  have hs1' : s - 1 ≠ 0 := fun h => hs1 (by rw [← neg_sub, h, neg_zero])
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : HasDerivAt (fun w : ℂ => 1 / (w - 1)) (-((s - 1) ^ 2)⁻¹) s := by
    have := (hasDerivAt_inv hs1').comp s ((hasDerivAt_id s).sub_const (1 : ℂ))
    convert this using 1
    · funext x; simp [one_div]
    · simp
  have hB := (TDLean.Zeta.differentiableOn_zetaDiffSum.differentiableAt
    (hopen.mem_nhds hs0)).hasDerivAt
  have hC : HasDerivAt TDLean.Zeta.zetaCont (-((s - 1) ^ 2)⁻¹ + deriv TDLean.Zeta.zetaDiffSum s)
      s := by
    have := hA.add hB
    convert this using 1
  exact hC.deriv

end TDLean.Spectral.CZetaDeriv3
