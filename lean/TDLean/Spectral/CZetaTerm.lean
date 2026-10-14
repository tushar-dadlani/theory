/-
  TDLean.Spectral.CZetaTerm

  ORACLE: spectral-theory/CZetaTerm.v

  WHAT IS PROVED. All twenty Rocq results. With `gC s x = x^{-s}`, `GC s x = x^{1-s}/(1-s)`
  (an antiderivative of `gC s` when `s ≠ 1`), `gderivC s x = -s x^{-s-1}` and the complex
  Euler–Maclaurin term `gtermC s n = (n+1)^{-s} - (GC s (n+2) - GC s (n+1))`:
  * base derivatives of `Re`/`Im` of `c^w K` (`Re_Cmul_deriv`, `Im_Cmul_deriv`),
    `|w x^{w-1}| = |w| x^{Re w - 1}` (`Cmod_wCpw`), the antiderivative relations
    (`ReGC_deriv`, `ImGC_deriv`, `RegC_deriv`, `ImgC_deriv`), `|gderivC| = |s| x^{-Re s-1}`
    (`Cmod_gderivC`);
  * for `Re s ≥ 0`, `s ≠ 1`: `|Re gtermC|, |Im gtermC| ≤ |s| (n+1)^{-Re s-1}` and
    `|gtermC| ≤ 2|s| (n+1)^{-Re s-1}` (`Re_gtermC_bound`, `Im_gtermC_bound`,
    `Cmod_gtermC_bound`);
  * `∑ (n+1)^{-p}` converges for `p > 1` (`pseries_cv`), hence `∑ gtermC s n` converges for
    `Re s > 0`, `s ≠ 1` (`gtermC_cv`); plus the helpers `Re_Cminus`, `Im_Cminus`, `exp_le`,
    `Rpow_negexp_anti`, `Rpow1`, `Un_cv_const`, `sum_tele`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Cpw x w = (x : ℂ)^w` for `x > 0`
  (`CexpFull.Cpw_eq_cpow`), Rocq `Rpower = Real.rpow` for positive bases, `INR (S n) = n + 1`,
  `Un_cv (sum_f_R0 ·) ↔ Tendsto` of `∑ range (N+1)`, `Cseries_cv` as in `CSeries`.
  The term is the repository's from-scratch ζ difference term:
  `gtermC s n = TDLean.Zeta.zetaDiff s n` for every `s ≠ 1` (`gtermC_eq_zetaDiff`; Rocq's
  antiderivative difference is the repo's block integral `TDLean.Zeta.intCpow_idx`). So the
  limit in `gtermC_cv` is named: `HasSum (gtermC s) (TDLean.Zeta.zetaDiffSum s)`
  (`gtermC_hasSum`), i.e. `∑ gtermC s n = ζ(s) - 1/(s-1)` with `ζ = TDLean.Zeta.zetaCont`
  (`gtermC_cv_zetaCont`), which the repository proves holomorphic on `Re s > 0`, `s ≠ 1`.
  `pseries_cv`'s limit is `∑' n, (n+1)^{-p}` (mathlib `Real.summable_one_div_nat_rpow`).

  FINDINGS. All true as stated. The factor `2` in `Cmod_gtermC_bound` is an artifact of
  bounding real and imaginary parts separately: `‖gtermC s n‖ ≤ |s| (n+1)^{-Re s-1}`
  (`norm_gtermC_le`, for `Re s ≥ 0`, `s ≠ 1`; the repository's `norm_zetaDiff_le` has it for
  `Re s > 0`). The hypothesis `s ≠ 1` is necessary for the bounds: at `s = 1` Rocq's
  `Cinv 0 = 0` makes `GC 1 = 0` and `gtermC 1 n = 1/(n+1)` (`gtermC_one`), which violates
  `|gtermC| ≤ 2(n+1)^{-2}` for `n ≥ 2` (`Cmod_gtermC_bound_fails_at_one`).
  `Cmod_wCpw` and `Cmod_gderivC` hold for every real `x`
  only through Rocq's `ln x = 0` convention for `x ≤ 0`. Axioms: the standard three.
-/
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CSeries
import TDLean.Zeta.Telescope

namespace TDLean.Spectral.CZetaTerm

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CPowBase

/-! ## Part 1: base derivatives -/

/-- ORACLE: spectral-theory/CZetaTerm.v : Cmod_wCpw. (Every real `x`, Coq's `Rpower`.) -/
theorem Cmod_wCpw (w : ℂ) (x : ℝ) : ‖w * Cpw x (w - 1)‖ = ‖w‖ * Rpower x (w.re - 1) := by
  rw [norm_mul, Cpw_mod]; simp

/-- ORACLE: spectral-theory/CZetaTerm.v : Re_Cmul_deriv. -/
theorem Re_Cmul_deriv (w K : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (Cpw t w * K).re) (w * Cpw x (w - 1) * K).re x := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt x ((Cpw_hasDerivAt x w hx).mul_const K)
  simpa using this

/-- ORACLE: spectral-theory/CZetaTerm.v : Im_Cmul_deriv. -/
theorem Im_Cmul_deriv (w K : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (Cpw t w * K).im) (w * Cpw x (w - 1) * K).im x := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt x ((Cpw_hasDerivAt x w hx).mul_const K)
  simpa using this

/-! ## Part 2: the term, its antiderivative, helpers -/

/-- ORACLE: spectral-theory/CZetaTerm.v : gC. `x^{-s}`. -/
noncomputable def gC (s : ℂ) (x : ℝ) : ℂ := Cpw x (-s)

/-- ORACLE: spectral-theory/CZetaTerm.v : GC. `x^{1-s}/(1-s)`. -/
noncomputable def GC (s : ℂ) (x : ℝ) : ℂ := Cpw x (1 - s) * (1 - s)⁻¹

/-- ORACLE: spectral-theory/CZetaTerm.v : gderivC. `-s x^{-s-1}`. -/
noncomputable def gderivC (s : ℂ) (x : ℝ) : ℂ := -s * Cpw x (-s - 1)

/-- ORACLE: spectral-theory/CZetaTerm.v : gtermC.
    `(n+1)^{-s} - (GC s (n+2) - GC s (n+1))`. -/
noncomputable def gtermC (s : ℂ) (n : ℕ) : ℂ :=
  gC s ((n : ℝ) + 1) - (GC s ((n : ℝ) + 2) - GC s ((n : ℝ) + 1))

/-- ORACLE: spectral-theory/CZetaTerm.v : Re_Cminus. -/
theorem Re_Cminus (a b : ℂ) : (a - b).re = a.re - b.re := sub_re a b

/-- ORACLE: spectral-theory/CZetaTerm.v : Im_Cminus. -/
theorem Im_Cminus (a b : ℂ) : (a - b).im = a.im - b.im := sub_im a b

/-- ORACLE: spectral-theory/CZetaTerm.v : exp_le. -/
theorem exp_le (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/CZetaTerm.v : Rpow_negexp_anti. (`Rpower = rpow`, base `> 0`.) -/
theorem Rpow_negexp_anti (x y e : ℝ) (hx : 0 < x) (hxy : x ≤ y) (he : 0 ≤ e) :
    y ^ (-e) ≤ x ^ (-e) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)

theorem gC_eq_GC_deriv (s : ℂ) (x : ℝ) (hs : 1 - s ≠ 0) :
    gC s x = (1 - s) * Cpw x (1 - s - 1) * (1 - s)⁻¹ := by
  rw [gC, show (1 - s - 1 : ℂ) = -s by ring]; field_simp

/-- ORACLE: spectral-theory/CZetaTerm.v : ReGC_deriv. -/
theorem ReGC_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun t => (GC s t).re) (gC s x).re x := by
  rw [gC_eq_GC_deriv s x hs]; exact Re_Cmul_deriv (1 - s) (1 - s)⁻¹ x hx

/-- ORACLE: spectral-theory/CZetaTerm.v : ImGC_deriv. -/
theorem ImGC_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun t => (GC s t).im) (gC s x).im x := by
  rw [gC_eq_GC_deriv s x hs]; exact Im_Cmul_deriv (1 - s) (1 - s)⁻¹ x hx

/-- ORACLE: spectral-theory/CZetaTerm.v : RegC_deriv. -/
theorem RegC_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (gC s t).re) (gderivC s x).re x :=
  Re_Cpw_deriv x (-s) hx

/-- ORACLE: spectral-theory/CZetaTerm.v : ImgC_deriv. -/
theorem ImgC_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (gC s t).im) (gderivC s x).im x :=
  Im_Cpw_deriv x (-s) hx

/-- ORACLE: spectral-theory/CZetaTerm.v : Cmod_gderivC. (Every real `x`, Coq's `Rpower`.) -/
theorem Cmod_gderivC (s : ℂ) (x : ℝ) : ‖gderivC s x‖ = ‖s‖ * Rpower x (-s.re - 1) := by
  rw [gderivC, norm_mul, norm_neg, Cpw_mod]; simp

/-! ## The term is the repository's ζ difference term -/

/-- `gtermC s n = TDLean.Zeta.zetaDiff s n` for `s ≠ 1`. -/
theorem gtermC_eq_zetaDiff (s : ℂ) (hs : s ≠ 1) (n : ℕ) :
    gtermC s n = TDLean.Zeta.zetaDiff s n := by
  have p1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have p2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [TDLean.Zeta.zetaDiff, TDLean.Zeta.intCpow_idx n hs, gtermC, gC, GC, GC,
    Cpw_eq_cpow p1, Cpw_eq_cpow p2, Cpw_eq_cpow p1]
  field_simp
  ring

/-- At `s = 1` (excluded in Rocq) the term is `1/(n+1)`: Rocq's `Cinv 0 = 0` kills `GC`. -/
theorem gtermC_one (n : ℕ) : gtermC 1 n = (((n : ℝ) + 1)⁻¹ : ℝ) := by
  have p1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gtermC, GC, GC, gC, sub_self, inv_zero, mul_zero, mul_zero, sub_self, sub_zero,
    Cpw_eq_cpow p1, Complex.cpow_neg_one]
  push_cast; ring

/-! ## Part 3: the bound -/

/-- `‖m^{-s} - x^{-s}‖ ≤ ‖s‖ m^{-Re s-1} (x - m)` for `0 < m ≤ x` and `Re s ≥ 0` (the
    repository's `TDLean.Zeta.norm_cpow_sub_le` assumes `Re s > 0`). -/
theorem norm_cpow_sub_le' {m x : ℝ} (hm : 0 < m) (hmx : m ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖((m : ℂ) ^ (-s) - (x : ℂ) ^ (-s))‖ ≤ ‖s‖ * m ^ (-s.re - 1) * (x - m) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hderiv : ∀ u ∈ Set.uIcc m x, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s))
      (-s * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hmx] at hu
    exact TDLean.Zeta.hasDerivAt_cpow_neg (by linarith [hu.1] : u ≠ 0) hs0
  have hcont : ContinuousOn (fun u : ℝ => -s * (u : ℂ) ^ (-s - 1)) (Set.uIcc m x) := by
    rw [Set.uIcc_of_le hmx]
    refine continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_)
    · exact Complex.continuous_ofReal.continuousOn
    · intro u hu
      exact Or.inl (by simpa using lt_of_lt_of_le hm hu.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hbound : ∀ u ∈ Set.uIoc m x, ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * m ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hmx] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hm hu.1.le
    rw [norm_mul, norm_neg, show (-s - 1 : ℂ) = -(s + 1) by ring,
      TDLean.Zeta.norm_cpow_neg_of_pos hu0]
    have : u ^ (-(s + 1).re) ≤ m ^ (-(s + 1).re) :=
      Real.rpow_le_rpow_of_nonpos hm hu.1.le (by simp; linarith)
    calc ‖s‖ * u ^ (-(s + 1).re) ≤ ‖s‖ * m ^ (-(s + 1).re) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg s)
      _ = ‖s‖ * m ^ (-s.re - 1) := by congr 2; simp; ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hFTC] at this
  calc ‖((m : ℂ) ^ (-s) - (x : ℂ) ^ (-s))‖ = ‖(x : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖ :=
        norm_sub_rev _ _
    _ ≤ ‖s‖ * m ^ (-s.re - 1) * |x - m| := this
    _ = ‖s‖ * m ^ (-s.re - 1) * (x - m) := by rw [abs_of_nonneg (by linarith)]

/-- The sharp bound: `‖gtermC s n‖ ≤ |s| (n+1)^{-Re s-1}` for `Re s ≥ 0`, `s ≠ 1`. -/
theorem norm_gtermC_le (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have hs : s ≠ 1 := fun h => hs1 (by rw [h]; ring)
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) := by linarith
  rw [gtermC_eq_zetaDiff s hs, TDLean.Zeta.zetaDiff_eq_integral]
  have hbd : ∀ x ∈ Set.uIoc ((n : ℝ) + 1) ((n : ℝ) + 2),
      ‖((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖
        ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    have hx1 : x - ((n : ℝ) + 1) ≤ 1 := by linarith [hx.2]
    calc _ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) * (x - ((n : ℝ) + 1)) :=
          norm_cpow_sub_le' hm hx.1.le hs0
      _ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) * 1 := by
          have hpos : 0 ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by positivity
          exact mul_le_mul_of_nonneg_left hx1 hpos
      _ = _ := mul_one _
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  refine this.trans (le_of_eq ?_)
  norm_num

/-- ORACLE: spectral-theory/CZetaTerm.v : Re_gtermC_bound. -/
theorem Re_gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(gtermC s n).re| ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) :=
  (Complex.abs_re_le_norm _).trans (norm_gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm.v : Im_gtermC_bound. -/
theorem Im_gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    |(gtermC s n).im| ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) :=
  (Complex.abs_im_le_norm _).trans (norm_gtermC_le s n hs0 hs1)

/-- ORACLE: spectral-theory/CZetaTerm.v : Cmod_gtermC_bound. (The `2` is an artifact:
    `norm_gtermC_le`.) -/
theorem Cmod_gtermC_bound (s : ℂ) (n : ℕ) (hs0 : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ 2 * (‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) := by
  have := norm_gtermC_le s n hs0 hs1
  have : 0 ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by positivity
  linarith

/-- The hypothesis `s ≠ 1` is necessary: at `s = 1`, `n = 2` the bound fails
    (`‖gtermC 1 2‖ = 1/3 > 2/9`). -/
theorem Cmod_gtermC_bound_fails_at_one :
    ¬ ‖gtermC 1 2‖ ≤ 2 * (‖(1 : ℂ)‖ * (((2 : ℕ) : ℝ) + 1) ^ (-(1 : ℂ).re - 1)) := by
  rw [gtermC_one]
  have h : (((2 : ℕ) : ℝ) + 1) ^ (-(1 : ℂ).re - 1) = (1 / 9 : ℝ) := by
    rw [show -(1 : ℂ).re - 1 = ((-2 : ℤ) : ℝ) by simp; norm_num, Real.rpow_intCast]
    norm_num
  rw [h, Complex.norm_real, norm_one]
  norm_num

/-! ## Part 4: convergence -/

/-- ORACLE: spectral-theory/CZetaTerm.v : Rpow1. -/
theorem Rpow1 (y : ℝ) : Rpower 1 y = 1 := by simp [Rpower, ln_of_pos one_pos]

/-- ORACLE: spectral-theory/CZetaTerm.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/CZetaTerm.v : sum_tele. -/
theorem sum_tele (u : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (u n - u (n + 1)) = u 0 - u (N + 1) :=
  Finset.sum_range_sub' u (N + 1)

/-- `∑ (n+1)^{-p}` is summable for `p > 1`. -/
theorem summable_pseries (p : ℝ) (hp : 1 < p) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-p) := by
  have := TDLean.Zeta.summable_rpow_shift (σ := p - 1) (by linarith)
  simpa [show -(p - 1) - 1 = -p by ring] using this

/-- ORACLE: spectral-theory/CZetaTerm.v : pseries_cv.
    The partial sums of `∑ (n+1)^{-p}` converge for `p > 1` (to `∑' n, (n+1)^{-p}`). -/
theorem pseries_cv (p : ℝ) (hp : 1 < p) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), ((n : ℝ) + 1) ^ (-p)) atTop
      (𝓝 (∑' n : ℕ, ((n : ℝ) + 1) ^ (-p))) :=
  (tendsto_add_atTop_iff_nat 1).2 (summable_pseries p hp).hasSum.tendsto_sum_nat

/-- The limit of `∑ gtermC s n` is the repository's `zetaDiffSum s`. -/
theorem gtermC_hasSum (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    HasSum (gtermC s) (TDLean.Zeta.zetaDiffSum s) := by
  have hs : s ≠ 1 := fun h => hs1 (by rw [h]; ring)
  have e : gtermC s = TDLean.Zeta.zetaDiff s := funext (gtermC_eq_zetaDiff s hs)
  rw [e]
  exact (TDLean.Zeta.summable_zetaDiff hs0).hasSum

/-- ORACLE: spectral-theory/CZetaTerm.v : gtermC_cv.
    For `Re s > 0`, `s ≠ 1`, the series `∑ gtermC s n` converges (Rocq `Cseries_cv`). -/
theorem gtermC_cv (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    ∃ Z, CSeries.Cseries_cv (gtermC s) Z :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (gtermC_hasSum s hs0 hs1)⟩

/-- The Rocq limit, named: `∑ gtermC s n = ζ(s) - 1/(s-1)` with ζ the repository's
    `TDLean.Zeta.zetaCont` (holomorphic on `Re s > 0`, `s ≠ 1`). -/
theorem gtermC_cv_zetaCont (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    CSeries.Cseries_cv (gtermC s) (TDLean.Zeta.zetaCont s - 1 / (s - 1)) := by
  have : TDLean.Zeta.zetaCont s - 1 / (s - 1) = TDLean.Zeta.zetaDiffSum s := by
    rw [TDLean.Zeta.zetaCont]; ring
  rw [this]
  exact CSeries.Cseries_cv_of_hasSum (gtermC_hasSum s hs0 hs1)

end TDLean.Spectral.CZetaTerm
