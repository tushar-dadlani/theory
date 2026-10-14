/-
  TDLean.Spectral.CZetaTerm2

  ORACLE: spectral-theory/CZetaTerm2.v

  WHAT IS PROVED. All fourteen Rocq results (and the two definitions). With
  `d2gtermC s n = d2k(−s)(n+1) − (d2sGC s (n+2) − d2sGC s (n+1))` (`d2k`: `CBaseDeriv`,
  `d2sGC`: `CBaseDeriv2`) and
  `d2bound s n = (2 log(n+2) + log(n+2)² |s|) (n+1)^{−Re s−1}`:
  * section facts `0 < a`, `1 ≤ a`, `a < b`, `b − a = 1` for `a = n+1`, `b = n+2`
    (`d2_Ha`, `d2_Ha1`, `d2_Hab`, `d2_Hba1`); `ln_le'` (monotonicity of `log`);
  * `|dd2k(−s) ζ| ≤ d2bound s n` for `a < ζ < b`, `Re s ≥ 0` (`dd2k_tail_bound`);
  * for `Re s ≥ 0`, `s ≠ 1`: `|Re d2gtermC|, |Im d2gtermC| ≤ d2bound` and
    `|d2gtermC| ≤ 2 d2bound` (`Re_d2gtermC_bound`, `Im_d2gtermC_bound`,
    `Cmod_d2gtermC_bound`);
  * `log x ≤ x^d/d` (`ln_le_rpow`), `x ↦ x^c` monotone for `c ≥ 0` (`Rpower_base_le`),
    `(xy)^z = x^z y^z` (`Rpower_mult_distr`), `∑ (n+2)^c (n+1)^{−p}` converges for
    `0 ≤ c`, `c + 1 < p` (`lnpow_pseries_cv`), and `∑ d2bound s n` converges for `Re s > 0`
    (`d2bound_sum_cv`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `ln`, `Rpower` are `Real.log`, `rpow` on the
  positive arguments used here (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`); `Un_cv (sum_f_R0 f)`
  is `Tendsto` of `∑ range (N+1)`; Rocq's `{T | …}` is `∃ T`, and the limits are `tsum`s
  (`Summable` versions: `summable_lnpow_pseries`, `summable_d2bound`). The two `MVT_cor2`
  passes are replaced by one mean-value inequality for the complex function
  (`norm_image_sub_le_of_norm_deriv_le_segment'`). `ln_le_rpow` is `Real.log_le_rpow_div`,
  `Rpower_base_le` is `Real.rpow_le_rpow`, `Rpower_mult_distr` is `Real.mul_rpow`.
  The name is now a theorem: `d2gtermC s n` IS the second `s`-derivative of the repository's
  ζ term, `deriv (deriv (fun s ↦ TDLean.Zeta.zetaDiff s n)) s = d2gtermC s n` for `s ≠ 1`
  (`d2gtermC_eq_deriv_deriv_zetaDiff`; also of Rocq's `gtermC`, `d2gtermC_eq_deriv_deriv`),
  with first derivative `d1gtermC`; and `∑ d2gtermC s n` converges absolutely for `Re s > 0`,
  `s ≠ 1` (`summable_d2gtermC`).

  FINDINGS. All true as stated. The factor `2` in `Cmod_d2gtermC_bound` is an artefact of
  bounding `Re` and `Im` separately: `‖d2gtermC s n‖ ≤ d2bound s n` (`norm_d2gtermC_le`).
  `dd2k_tail_bound` holds on the closed interval `[a, b]` (`dd2k_bound_Icc`); it uses
  `Re s ≥ 0` (through `Re s + 1 ≥ 0`). `ln_le_rpow` holds for all `x ≥ 0`; `Rpower_base_le`
  is Rocq's `Rpower` (where `ln` is `0` on `(−∞, 0]`) only for positive bases, as stated.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CBaseDeriv2
import TDLean.Zeta.Holo

namespace TDLean.Spectral.CZetaTerm2

open Complex Finset Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase TDLean.Spectral.CBaseDeriv TDLean.Spectral.CBaseDeriv2
  TDLean.Spectral.CZetaTerm

/-- ORACLE: spectral-theory/CZetaTerm2.v : ln_le'. -/
theorem ln_le' (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE (definition): spectral-theory/CZetaTerm2.v : d2gtermC. -/
noncomputable def d2gtermC (s : ℂ) (n : ℕ) : ℂ :=
  d2k (-s) ((n : ℝ) + 1) - (d2sGC s ((n : ℝ) + 2) - d2sGC s ((n : ℝ) + 1))

/-- ORACLE (definition): spectral-theory/CZetaTerm2.v : d2bound.
    `(2 log(n+2) + log(n+2)² |s|) (n+1)^{−Re s−1}`. -/
noncomputable def d2bound (s : ℂ) (n : ℕ) : ℝ :=
  (2 * Real.log ((n : ℝ) + 2) + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * ‖s‖)
    * ((n : ℝ) + 1) ^ (-s.re - 1)

/-- `d2bound` with Rocq's `ln`, `Rpower`. -/
theorem d2bound_coq (s : ℂ) (n : ℕ) :
    d2bound s n = (2 * ln ((n : ℝ) + 2) + ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * ‖s‖)
      * Rpower ((n : ℝ) + 1) (-s.re - 1) := by
  rw [d2bound, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CZetaTerm2.v : d2_Ha. -/
theorem d2_Ha (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

/-- ORACLE: spectral-theory/CZetaTerm2.v : d2_Ha1. -/
theorem d2_Ha1 (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- ORACLE: spectral-theory/CZetaTerm2.v : d2_Hab. -/
theorem d2_Hab (n : ℕ) : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith

/-- ORACLE: spectral-theory/CZetaTerm2.v : d2_Hba1. -/
theorem d2_Hba1 (n : ℕ) : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring

/-- `dd2k_tail_bound` on the closed interval `[n+1, n+2]`. -/
theorem dd2k_bound_Icc (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (z : ℝ)
    (hza : (n : ℝ) + 1 ≤ z) (hzb : z ≤ (n : ℝ) + 2) : ‖dd2k (-s) z‖ ≤ d2bound s n := by
  have ha1 := d2_Ha1 n
  have hz1 : 1 ≤ z := ha1.trans hza
  have hzpos : 0 < z := by linarith
  have hlz0 : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hlzb : Real.log z ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hzpos hzb
  refine (Cmod_dd2k (-s) z hz1).trans ?_
  have hl2 : 0 ≤ Real.log ((n : ℝ) + 2) := hlz0.trans hlzb
  rw [ln_of_pos hzpos, Rpower_eq_rpow hzpos, norm_neg, neg_re, d2bound]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
  · have := Rpow_negexp_anti ((n : ℝ) + 1) z (s.re + 1) (d2_Ha n) hza (by linarith)
    rwa [show -(s.re + 1) = -s.re - 1 by ring] at this

/-- ORACLE: spectral-theory/CZetaTerm2.v : dd2k_tail_bound.
    `|dd2k(−s) ζ| ≤ d2bound s n` for `n+1 < ζ < n+2` (`Re s ≥ 0`). -/
theorem dd2k_tail_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (zeta : ℝ)
    (hza : (n : ℝ) + 1 < zeta) (hzb : zeta < (n : ℝ) + 2) :
    ‖dd2k (-s) zeta‖ ≤ d2bound s n :=
  dd2k_bound_Icc s n hs0 zeta hza.le hzb.le

/-- Sharp form of the Rocq bound: `‖d2gtermC s n‖ ≤ d2bound s n` (`Re s ≥ 0`, `s ≠ 1`). -/
theorem norm_d2gtermC_le (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖d2gtermC s n‖ ≤ d2bound s n := by
  set a : ℝ := (n : ℝ) + 1
  set b : ℝ := (n : ℝ) + 2
  have ha : 0 < a := d2_Ha n
  have hab : a ≤ b := (d2_Hab n).le
  -- `φ t = d2sGC s t − t · d2k(−s) a` has derivative `d2k(−s) t − d2k(−s) a`
  set φ : ℝ → ℂ := fun t => d2sGC s t - (t : ℂ) * d2k (-s) a
  have hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (d2k (-s) t - d2k (-s) a) t := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have := (d2sGC_hasDerivAt s t htp hs1).sub
      ((hasDerivAt_id t).ofReal_comp.mul_const (d2k (-s) a))
    simpa using this
  -- `‖d2k(−s) t − d2k(−s) a‖ ≤ d2bound · (t − a)` on `[a, b]`
  have hk : ∀ t ∈ Set.Icc a b, ‖d2k (-s) t - d2k (-s) a‖ ≤ d2bound s n * (t - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := dd2k (-s)) ?_ ?_
    · intro t ht
      exact (d2k_hasDerivAt (-s) t (lt_of_lt_of_le ha ht.1)).hasDerivWithinAt
    · intro t ht
      exact dd2k_bound_Icc s n hs0 t ht.1 (le_trans ht.2.le le_rfl)
  have hk1 : ∀ t ∈ Set.Ico a b, ‖d2k (-s) t - d2k (-s) a‖ ≤ d2bound s n := by
    intro t ht
    refine (hk t ⟨ht.1, ht.2.le⟩).trans ?_
    have h0 : 0 ≤ d2bound s n := (norm_nonneg _).trans (dd2k_bound_Icc s n hs0 a le_rfl hab)
    have : t - a ≤ 1 := by simp only [a, b] at ht ⊢; linarith [ht.2]
    nlinarith [ht.1]
  have hmvi := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hφ t ht).hasDerivWithinAt) hk1 b ⟨hab, le_rfl⟩
  have e : φ b - φ a = -d2gtermC s n := by
    simp only [φ, d2gtermC, a, b]; push_cast; ring
  rw [e, norm_neg, show b - a = 1 by simp [a, b]; ring, mul_one] at hmvi
  exact hmvi

/-- ORACLE: spectral-theory/CZetaTerm2.v : Re_d2gtermC_bound. -/
theorem Re_d2gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(d2gtermC s n).re| ≤ d2bound s n :=
  (abs_re_le_norm _).trans (norm_d2gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm2.v : Im_d2gtermC_bound. -/
theorem Im_d2gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(d2gtermC s n).im| ≤ d2bound s n :=
  (abs_im_le_norm _).trans (norm_d2gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm2.v : Cmod_d2gtermC_bound. (Sharp: `norm_d2gtermC_le`.) -/
theorem Cmod_d2gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖d2gtermC s n‖ ≤ 2 * d2bound s n := by
  have h := norm_d2gtermC_le s n hs0 hs1
  linarith [(norm_nonneg _).trans h]

/-! ## Part B: summability -/

/-- ORACLE: spectral-theory/CZetaTerm2.v : ln_le_rpow. `log x ≤ x^d/d` (`x ≥ 1`, `d > 0`). -/
theorem ln_le_rpow (d x : ℝ) (hd : 0 < d) (hx : 1 ≤ x) : Real.log x ≤ d⁻¹ * x ^ d := by
  rw [inv_mul_eq_div]; exact Real.log_le_rpow_div (by linarith) hd

/-- ORACLE: spectral-theory/CZetaTerm2.v : Rpower_base_le. -/
theorem Rpower_base_le (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) : x ^ c ≤ y ^ c :=
  Real.rpow_le_rpow hx.le hxy hc

/-- ORACLE: spectral-theory/CZetaTerm2.v : Rpower_mult_distr. -/
theorem Rpower_mult_distr (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ z = x ^ z * y ^ z :=
  Real.mul_rpow hx.le hy.le

/-- The weighted p-series is summable. -/
theorem summable_lnpow_pseries (c p : ℝ) (hc : 0 ≤ c) (hcp : c + 1 < p) :
    Summable fun n : ℕ => ((n : ℝ) + 2) ^ c * ((n : ℝ) + 1) ^ (-p) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_pseries (p - c) (by linarith)).mul_left (2 ^ c))
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 2) ^ c * ((n : ℝ) + 1) ^ (-p)
      ≤ (2 * ((n : ℝ) + 1)) ^ c * ((n : ℝ) + 1) ^ (-p) := by
        gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    _ = 2 ^ c * ((n : ℝ) + 1) ^ (-(p - c)) := by
        rw [Real.mul_rpow (by norm_num) h1.le, mul_assoc, ← Real.rpow_add h1]; ring_nf

/-- ORACLE: spectral-theory/CZetaTerm2.v : lnpow_pseries_cv.
    `∑ (n+2)^c (n+1)^{−p}` converges for `0 ≤ c`, `c + 1 < p`. -/
theorem lnpow_pseries_cv (c p : ℝ) (hc : 0 ≤ c) (hcp : c + 1 < p) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), ((n : ℝ) + 2) ^ c * ((n : ℝ) + 1) ^ (-p))
      atTop (𝓝 T) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2
    (summable_lnpow_pseries c p hc hcp).hasSum.tendsto_sum_nat⟩

/-- `d2bound s` is summable for `Re s > 0`. -/
theorem summable_d2bound (s : ℂ) (hs : 0 < s.re) : Summable (d2bound s) := by
  set c := s.re / 2
  set K : ℝ := 4 / s.re + ‖s‖ * (4 / s.re) * (4 / s.re)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_lnpow_pseries c (s.re + 1) (by positivity) (by simp only [c]; linarith)).mul_left
      K)
  · have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    rw [d2bound]; positivity
  · set b : ℝ := (n : ℝ) + 2
    have hb1 : 1 ≤ b := by simp only [b]; linarith [n.cast_nonneg (α := ℝ)]
    have hl0 : 0 ≤ Real.log b := Real.log_nonneg hb1
    have hlin : Real.log b ≤ 2 / s.re * b ^ c := by
      have := ln_le_rpow c b (by positivity) hb1
      rwa [show c⁻¹ = 2 / s.re by simp only [c]; field_simp] at this
    have hq : Real.log b ≤ 4 / s.re * b ^ (s.re / 4) := by
      have := ln_le_rpow (s.re / 4) b (by positivity) hb1
      rwa [show (s.re / 4)⁻¹ = 4 / s.re by field_simp] at this
    have hsq : Real.log b * Real.log b ≤ (4 / s.re) * (4 / s.re) * b ^ c := by
      have hbq : 0 ≤ b ^ (s.re / 4) := by positivity
      calc Real.log b * Real.log b
          ≤ (4 / s.re * b ^ (s.re / 4)) * (4 / s.re * b ^ (s.re / 4)) :=
            mul_le_mul hq hq hl0 (by positivity)
        _ = (4 / s.re) * (4 / s.re) * (b ^ (s.re / 4) * b ^ (s.re / 4)) := by ring
        _ = (4 / s.re) * (4 / s.re) * b ^ c := by
            rw [← Real.rpow_add (by linarith)]; congr 2; simp only [c]; ring
    have hpow : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 1) := by positivity
    rw [d2bound, show -(s.re + 1) = -s.re - 1 by ring]
    change (2 * Real.log b + Real.log b * Real.log b * ‖s‖) * ((n : ℝ) + 1) ^ (-s.re - 1)
      ≤ K * (b ^ c * ((n : ℝ) + 1) ^ (-s.re - 1))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hpow
    have hs' : 0 ≤ ‖s‖ := norm_nonneg s
    have : 2 * Real.log b ≤ 4 / s.re * b ^ c := by
      have : 2 * (2 / s.re * b ^ c) = 4 / s.re * b ^ c := by ring
      linarith
    have : Real.log b * Real.log b * ‖s‖ ≤ ‖s‖ * ((4 / s.re) * (4 / s.re) * b ^ c) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq hs'
    simp only [K]; nlinarith

/-- ORACLE: spectral-theory/CZetaTerm2.v : d2bound_sum_cv.
    `∑ d2bound s n` converges for `Re s > 0`. -/
theorem d2bound_sum_cv (s : ℂ) (hs : 0 < s.re) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), d2bound s n) atTop (𝓝 T) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2 (summable_d2bound s hs).hasSum.tendsto_sum_nat⟩

/-- Consequence: `∑ d2gtermC s n` converges absolutely for `Re s > 0`, `s ≠ 1`. -/
theorem summable_d2gtermC (s : ℂ) (hs : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    Summable (d2gtermC s) :=
  Summable.of_norm_bounded (summable_d2bound s hs) (fun n => norm_d2gtermC_le s n hs.le hs1)

/-! ## `d2gtermC` is the second `s`-derivative of the ζ term -/

/-- The first `s`-derivative of `gtermC s n`. -/
noncomputable def d1gtermC (s : ℂ) (n : ℕ) : ℂ :=
  -((ln ((n : ℝ) + 1) : ℂ) * Cpw ((n : ℝ) + 1) (-s))
    - (d1sGC s ((n : ℝ) + 2) - d1sGC s ((n : ℝ) + 1))

theorem Cpw_neg_hasDerivAt_s (t : ℝ) (s : ℂ) :
    HasDerivAt (fun s => Cpw t (-s)) (-((ln t : ℂ) * Cpw t (-s))) s := by
  have h := (TDLean.Spectral.CPower.Cpw_deriv_all t (-s)).comp s (hasDerivAt_id s).neg
  simpa using h

theorem gtermC_hasDerivAt_s (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun s => gtermC s n) (d1gtermC s n) s := by
  have := (Cpw_neg_hasDerivAt_s ((n : ℝ) + 1) s).sub
    ((GC_hasDerivAt_s s ((n : ℝ) + 2) hs).sub (GC_hasDerivAt_s s ((n : ℝ) + 1) hs))
  simpa [gtermC, gC, d1gtermC] using this

theorem d1gtermC_hasDerivAt_s (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun s => d1gtermC s n) (d2gtermC s n) s := by
  have h1 := ((Cpw_neg_hasDerivAt_s ((n : ℝ) + 1) s).const_mul (ln ((n : ℝ) + 1) : ℂ)).neg
  have := h1.sub
    ((d1sGC_hasDerivAt_s s ((n : ℝ) + 2) hs).sub (d1sGC_hasDerivAt_s s ((n : ℝ) + 1) hs))
  convert this using 1
  simp only [d2gtermC, d2k]; push_cast; ring

theorem eventually_ne_one {s : ℂ} (hs : 1 - s ≠ 0) : ∀ᶠ w in 𝓝 s, 1 - w ≠ 0 :=
  (continuous_const.sub continuous_id).continuousAt.eventually_ne hs

/-- `d2gtermC s n` is the second `s`-derivative of Rocq's `gtermC · n` (`s ≠ 1`). -/
theorem d2gtermC_eq_deriv_deriv (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    deriv (deriv fun s => gtermC s n) s = d2gtermC s n := by
  have he : deriv (fun s => gtermC s n) =ᶠ[𝓝 s] fun w => d1gtermC w n :=
    (eventually_ne_one hs).mono fun w hw => (gtermC_hasDerivAt_s w n hw).deriv
  rw [he.deriv_eq]; exact (d1gtermC_hasDerivAt_s s n hs).deriv

/-- `d2gtermC s n` is the second `s`-derivative of the repository's `TDLean.Zeta.zetaDiff · n`
    (`s ≠ 1`). -/
theorem d2gtermC_eq_deriv_deriv_zetaDiff (s : ℂ) (n : ℕ) (hs : 1 - s ≠ 0) :
    deriv (deriv fun s => TDLean.Zeta.zetaDiff s n) s = d2gtermC s n := by
  have he : (fun s => TDLean.Zeta.zetaDiff s n) =ᶠ[𝓝 s] fun s => gtermC s n :=
    (eventually_ne_one hs).mono fun w hw =>
      (gtermC_eq_zetaDiff w (fun h => hw (by rw [h]; ring)) n).symm
  have he' : deriv (fun s => TDLean.Zeta.zetaDiff s n) =ᶠ[𝓝 s] deriv fun s => gtermC s n :=
    he.eventuallyEq_nhds.mono fun w hw => hw.deriv_eq
  rw [he'.deriv_eq]; exact d2gtermC_eq_deriv_deriv s n hs

end TDLean.Spectral.CZetaTerm2
