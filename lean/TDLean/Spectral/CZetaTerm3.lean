/-
  TDLean.Spectral.CZetaTerm3

  ORACLE: spectral-theory/CZetaTerm3.v

  WHAT IS PROVED. All twelve Rocq results (and the definition `d3bound`), one order up from
  `CZetaTerm2`. With `d3gtermC s n = d3k s (n+1) − (d3sGC s (n+2) − d3sGC s (n+1))`
  (`CZetaDeriv5`) and
  `d3bound s n = (3 log²(n+2) + log³(n+2) |s|) (n+1)^{−Re s−1}`:
  * `d3k s u = d3kb (−s) u` (`d3k_eq`) and the `t`-derivatives of `Re/Im d3k s`
    (`Re_d3k_deriv`, `Im_d3k_deriv`, every `c > 0`);
  * section facts `0 < a`, `1 ≤ a`, `a < b`, `b − a = 1` for `a = n+1`, `b = n+2`
    (`d3_Ha`, `d3_Ha1`, `d3_Hab`, `d3_Hba1`);
  * `|dd3kb(−s) ζ| ≤ d3bound s n` for `a < ζ < b`, `Re s ≥ 0` (`dd3kb_tail_bound`);
  * for `Re s ≥ 0`, `s ≠ 1`: `|Re d3gtermC|, |Im d3gtermC| ≤ d3bound` and
    `|d3gtermC| ≤ 2 d3bound` (`Re_d3gtermC_bound`, `Im_d3gtermC_bound`,
    `Cmod_d3gtermC_bound`);
  * `∑ d3bound s n` converges for `Re s > 0` (`d3bound_sum_cv`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `ln`, `Rpower` are `Real.log`, `rpow` on the
  positive arguments used (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`; `d3bound_coq`);
  `derivable_pt_lim` is `HasDerivAt`; `{T | Un_cv (sum_f_R0 …) T}` is `∃ T, Tendsto …`, the
  limit being a `tsum` (`summable_d3bound`). The two `MVT_cor2` passes are replaced by one
  mean-value inequality for the complex function
  (`norm_image_sub_le_of_norm_deriv_le_segment'`), as in `CZetaTerm2`. `d3gtermC s n` is the
  third `s`-derivative of the repository's ζ term (`CZetaDeriv5.deriv3_zetaDiff_eq_d3gtermC`),
  so `∑ deriv³ (zetaDiff · n) s` converges absolutely for `Re s > 0`, `s ≠ 1`
  (`summable_d3gtermC`, `summable_deriv3_zetaDiff`).

  FINDINGS. All true as stated. The factor `2` in `Cmod_d3gtermC_bound` is an artefact of
  bounding `Re` and `Im` separately: `‖d3gtermC s n‖ ≤ d3bound s n` (`norm_d3gtermC_le`).
  `dd3kb_tail_bound` holds on the closed interval `[a, b]` (`dd3kb_bound_Icc`). `d3k_eq` holds
  for every real `u` (it is `CD3sGCKnot.d3k_eq_d3kb`). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CD3sGCKnot

namespace TDLean.Spectral.CZetaTerm3

open Complex Finset Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZetaTerm2 TDLean.Spectral.CBaseDeriv3
  TDLean.Spectral.CZetaDeriv5 TDLean.Spectral.CD3sGCKnot

/-- ORACLE (definition): spectral-theory/CZetaTerm3.v : d3bound.
    `(3 log²(n+2) + log³(n+2) |s|) (n+1)^{−Re s−1}`. -/
noncomputable def d3bound (s : ℂ) (n : ℕ) : ℝ :=
  (3 * (Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
    + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * ‖s‖)
    * ((n : ℝ) + 1) ^ (-s.re - 1)

/-- `d3bound` with Rocq's `ln`, `Rpower`. -/
theorem d3bound_coq (s : ℂ) (n : ℕ) :
    d3bound s n = (3 * (ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2))
      + ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * ‖s‖)
      * Rpower ((n : ℝ) + 1) (-s.re - 1) := by
  rw [d3bound, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3k_eq. -/
theorem d3k_eq (s : ℂ) (u : ℝ) : d3k s u = d3kb (-s) u := d3k_eq_d3kb s u

/-- ORACLE: spectral-theory/CZetaTerm3.v : Re_d3k_deriv. -/
theorem Re_d3k_deriv (s : ℂ) (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => (d3k s t).re) (dd3kb (-s) c).re c := by
  simpa only [d3k_eq] using Re_d3kb_deriv (-s) c hc

/-- ORACLE: spectral-theory/CZetaTerm3.v : Im_d3k_deriv. -/
theorem Im_d3k_deriv (s : ℂ) (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => (d3k s t).im) (dd3kb (-s) c).im c := by
  simpa only [d3k_eq] using Im_d3kb_deriv (-s) c hc

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3_Ha. -/
theorem d3_Ha (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3_Ha1. -/
theorem d3_Ha1 (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3_Hab. -/
theorem d3_Hab (n : ℕ) : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3_Hba1. -/
theorem d3_Hba1 (n : ℕ) : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring

/-- `dd3kb_tail_bound` on the closed interval `[n+1, n+2]`. -/
theorem dd3kb_bound_Icc (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (z : ℝ)
    (hza : (n : ℝ) + 1 ≤ z) (hzb : z ≤ (n : ℝ) + 2) : ‖dd3kb (-s) z‖ ≤ d3bound s n := by
  have ha1 := d3_Ha1 n
  have hz1 : 1 ≤ z := ha1.trans hza
  have hzpos : 0 < z := by linarith
  have hlz0 : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hlzb : Real.log z ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hzpos hzb
  refine (Cmod_dd3kb (-s) z hz1).trans ?_
  have hl2 : 0 ≤ Real.log ((n : ℝ) + 2) := hlz0.trans hlzb
  rw [ln_of_pos hzpos, Rpower_eq_rpow hzpos, norm_neg, neg_re, d3bound]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
  · have := Rpow_negexp_anti ((n : ℝ) + 1) z (s.re + 1) (d3_Ha n) hza (by linarith)
    rwa [show -(s.re + 1) = -s.re - 1 by ring] at this

/-- ORACLE: spectral-theory/CZetaTerm3.v : dd3kb_tail_bound.
    `|dd3kb(−s) ζ| ≤ d3bound s n` for `n+1 < ζ < n+2` (`Re s ≥ 0`). -/
theorem dd3kb_tail_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (zeta : ℝ)
    (hza : (n : ℝ) + 1 < zeta) (hzb : zeta < (n : ℝ) + 2) :
    ‖dd3kb (-s) zeta‖ ≤ d3bound s n :=
  dd3kb_bound_Icc s n hs0 zeta hza.le hzb.le

/-- Sharp form of the Rocq bound: `‖d3gtermC s n‖ ≤ d3bound s n` (`Re s ≥ 0`, `s ≠ 1`). -/
theorem norm_d3gtermC_le (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖d3gtermC s n‖ ≤ d3bound s n := by
  set a : ℝ := (n : ℝ) + 1
  set b : ℝ := (n : ℝ) + 2
  have ha : 0 < a := d3_Ha n
  have hab : a ≤ b := (d3_Hab n).le
  set φ : ℝ → ℂ := fun t => d3sGC s t - (t : ℂ) * d3k s a
  have hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (d3k s t - d3k s a) t := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have := (d3sGC_hasDerivAt s t htp hs1).sub
      ((hasDerivAt_id t).ofReal_comp.mul_const (d3k s a))
    simpa using this
  have hk : ∀ t ∈ Set.Icc a b, ‖d3k s t - d3k s a‖ ≤ d3bound s n * (t - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := d3k s) (f' := dd3kb (-s)) ?_ ?_
    · intro t ht
      have h := d3kb_hasDerivAt (-s) t (lt_of_lt_of_le ha ht.1)
      have he : d3k s = d3kb (-s) := funext (d3k_eq s)
      rw [he]; exact h.hasDerivWithinAt
    · intro t ht
      exact dd3kb_bound_Icc s n hs0 t ht.1 (le_trans ht.2.le le_rfl)
  have hk1 : ∀ t ∈ Set.Ico a b, ‖d3k s t - d3k s a‖ ≤ d3bound s n := by
    intro t ht
    refine (hk t ⟨ht.1, ht.2.le⟩).trans ?_
    have h0 : 0 ≤ d3bound s n := (norm_nonneg _).trans (dd3kb_bound_Icc s n hs0 a le_rfl hab)
    have : t - a ≤ 1 := by simp only [a, b] at ht ⊢; linarith [ht.2]
    nlinarith [ht.1]
  have hmvi := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hφ t ht).hasDerivWithinAt) hk1 b ⟨hab, le_rfl⟩
  have e : φ b - φ a = -d3gtermC s n := by
    simp only [φ, d3gtermC, a, b]; push_cast; ring
  rw [e, norm_neg, show b - a = 1 by simp [a, b]; ring, mul_one] at hmvi
  exact hmvi

/-- ORACLE: spectral-theory/CZetaTerm3.v : Re_d3gtermC_bound. -/
theorem Re_d3gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(d3gtermC s n).re| ≤ d3bound s n :=
  (abs_re_le_norm _).trans (norm_d3gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm3.v : Im_d3gtermC_bound. -/
theorem Im_d3gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(d3gtermC s n).im| ≤ d3bound s n :=
  (abs_im_le_norm _).trans (norm_d3gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm3.v : Cmod_d3gtermC_bound. (Sharp: `norm_d3gtermC_le`.) -/
theorem Cmod_d3gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖d3gtermC s n‖ ≤ 2 * d3bound s n := by
  have h := norm_d3gtermC_le s n hs0 hs1
  linarith [(norm_nonneg _).trans h]

/-! ## Summability -/

/-- `d3bound s` is summable for `Re s > 0`. -/
theorem summable_d3bound (s : ℂ) (hs : 0 < s.re) : Summable (d3bound s) := by
  set c := s.re / 2
  set K : ℝ := 3 * ((4 / s.re) * (4 / s.re)) + ‖s‖ * ((6 / s.re) * ((6 / s.re) * (6 / s.re)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_lnpow_pseries c (s.re + 1) (by positivity) (by simp only [c]; linarith)).mul_left
      K)
  · have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    rw [d3bound]; positivity
  · set b : ℝ := (n : ℝ) + 2
    have hb1 : 1 ≤ b := by simp only [b]; linarith [n.cast_nonneg (α := ℝ)]
    have hl0 : 0 ≤ Real.log b := Real.log_nonneg hb1
    have hq : Real.log b ≤ 4 / s.re * b ^ (s.re / 4) := by
      have := ln_le_rpow (s.re / 4) b (by positivity) hb1
      rwa [show (s.re / 4)⁻¹ = 4 / s.re by field_simp] at this
    have hq6 : Real.log b ≤ 6 / s.re * b ^ (s.re / 6) := by
      have := ln_le_rpow (s.re / 6) b (by positivity) hb1
      rwa [show (s.re / 6)⁻¹ = 6 / s.re by field_simp] at this
    have hsq : Real.log b * Real.log b ≤ (4 / s.re) * (4 / s.re) * b ^ c := by
      have hbq : 0 ≤ b ^ (s.re / 4) := by positivity
      calc Real.log b * Real.log b
          ≤ (4 / s.re * b ^ (s.re / 4)) * (4 / s.re * b ^ (s.re / 4)) :=
            mul_le_mul hq hq hl0 (by positivity)
        _ = (4 / s.re) * (4 / s.re) * (b ^ (s.re / 4) * b ^ (s.re / 4)) := by ring
        _ = (4 / s.re) * (4 / s.re) * b ^ c := by
            rw [← Real.rpow_add (by linarith)]; congr 2; simp only [c]; ring
    have hcube : Real.log b * Real.log b * Real.log b
        ≤ (6 / s.re) * ((6 / s.re) * (6 / s.re)) * b ^ c := by
      have hbq : 0 ≤ b ^ (s.re / 6) := by positivity
      have h6 : 0 ≤ 6 / s.re * b ^ (s.re / 6) := by positivity
      calc Real.log b * Real.log b * Real.log b
          ≤ (6 / s.re * b ^ (s.re / 6)) * (6 / s.re * b ^ (s.re / 6))
              * (6 / s.re * b ^ (s.re / 6)) :=
            mul_le_mul (mul_le_mul hq6 hq6 hl0 h6) hq6 hl0 (by positivity)
        _ = (6 / s.re) * ((6 / s.re) * (6 / s.re))
              * (b ^ (s.re / 6) * (b ^ (s.re / 6) * b ^ (s.re / 6))) := by ring
        _ = (6 / s.re) * ((6 / s.re) * (6 / s.re)) * b ^ c := by
            rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
            congr 2; simp only [c]; ring
    have hpow : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 1) := by positivity
    rw [d3bound, show -(s.re + 1) = -s.re - 1 by ring]
    change (3 * (Real.log b * Real.log b) + Real.log b * Real.log b * Real.log b * ‖s‖)
        * ((n : ℝ) + 1) ^ (-s.re - 1)
      ≤ K * (b ^ c * ((n : ℝ) + 1) ^ (-s.re - 1))
    rw [← mul_assoc K]
    refine mul_le_mul_of_nonneg_right ?_ hpow
    have hs' : 0 ≤ ‖s‖ := norm_nonneg s
    have : Real.log b * Real.log b * Real.log b * ‖s‖
        ≤ ‖s‖ * ((6 / s.re) * ((6 / s.re) * (6 / s.re)) * b ^ c) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcube hs'
    simp only [K]; nlinarith

/-- ORACLE: spectral-theory/CZetaTerm3.v : d3bound_sum_cv.
    `∑ d3bound s n` converges for `Re s > 0`. -/
theorem d3bound_sum_cv (s : ℂ) (hs : 0 < s.re) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), d3bound s n) atTop (𝓝 T) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2 (summable_d3bound s hs).hasSum.tendsto_sum_nat⟩

/-- `∑ d3gtermC s n` converges absolutely for `Re s > 0`, `s ≠ 1`. -/
theorem summable_d3gtermC (s : ℂ) (hs : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    Summable (d3gtermC s) :=
  Summable.of_norm_bounded (summable_d3bound s hs) (fun n => norm_d3gtermC_le s n hs.le hs1)

/-- The third `s`-derivatives of the repository's ζ terms are absolutely summable on
`Re s > 0`, `s ≠ 1`, each bounded by `d3bound s n`. -/
theorem summable_deriv3_zetaDiff (s : ℂ) (hs : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    Summable fun n => deriv (deriv (deriv fun w => TDLean.Zeta.zetaDiff w n)) s := by
  simpa only [deriv3_zetaDiff_eq_d3gtermC s _ hs1] using summable_d3gtermC s hs hs1

end TDLean.Spectral.CZetaTerm3
