/-
  TDLean.Spectral.LaplaceFull

  ORACLE: spectral-theory/LaplaceFull.v

  WHAT IS PROVED. All 25 Rocq results and the definitions `lint`, `LT`, `tailmaj`, `gfull`.
  * Part 1 (exponential-tail core): `∫_A^B e^{−at} dt = (e^{−aA} − e^{−aB})/a` (`exp_int_AB`,
    scaled `exp_int_AB_scaled`, every Riemann witness) and its `B → ∞` limit `e^{−aA}/a`
    (`exp_improper_tail`), with the small helpers (`Un_cv_const`, `Un_cv_cscal_R`,
    `cv_infty_scal_pos`, `exp_neg_cv0`, `neg_lin_deriv`, `exp_neg_scaled_cont`,
    `exp_scaled_deriv`, `Bexp_cont`).
  * Part 2: for `f` continuous with `‖f‖ ≤ B` everywhere and `Re z > 0`, the truncated Laplace
    transform `LT f z T = ∫_0^T f(t) e^{−zt} dt` satisfies
    `‖LT z T' − LT z T‖ ≤ 2B (e^{−xT} − e^{−xT'})/x` (`LT_tail_bound`, `x = Re z`), hence
    `≤ 2B e^{−xT}/x` (`LT_tail_bound'`).
  * Part 3: the truncations at integers are Cauchy (`Lseq_Re_cauchy`, `Lseq_Im_cauchy`), the
    full transform `gfull` is their limit (`gfull_cv`), and
    `‖gfull z − LT z T‖ ≤ 2B e^{−xT}/x` for `T ≥ 0` (`gfull_tail`).

  TRANSCRIPTION. `Ccont` is `Continuous` (`CIntegral2.Ccont_iff`), `Cmod` is `‖·‖`,
  `Cintf … 0 T` is `∫ t in 0..T` (`CIntegral2.Cintf_eq`; bridge `LT_eq_Cintf`), `Un_cv`,
  `cv_infty`, `CUn_cv` are `Tendsto` (`CoqReals.Un_cv_iff`, `cv_infty_iff`,
  `CSeries.CUn_cv_iff`), `Cauchy_crit` is `CauchySeq`, `continuity_pt` is kept (Rocq's,
  `CoqReals.continuity_pt_iff`), `derivable_pt_lim` is `HasDerivAt`. The section variables
  `f, Hfc, B, Hfb` become explicit arguments. Rocq's `gfull z Hz` is built from `R_complete`
  limits of `Re`, `Im` of `LT z n`; here `gfull f z` is DEFINED as mathlib's improper integral
  `∫ t in Ioi 0, f t · e^{−zt}`, and `gfull_cv` proves that it is that limit, so the two
  definitions agree whenever `Re z > 0` (uniqueness of limits).

  MATHLIB / NEWMAN IDENTIFICATIONS (beyond Rocq).
  * `LT_eq_gT`: `LT f z T = TDLean.Newman.gT f T z`, Newman's truncated transform.
  * `gfull_eq_integral`, `integrableOn_lint`: `gfull` is a Lebesgue integral over `(0, ∞)`.
  * `gfull_tail_sharp`: the sharp `‖gfull z − LT z T‖ ≤ B e^{−xT}/x` (Newman's
    `norm_laplaceTail_le`, via `sub_gT_eq_tail`); `LT_tail_bound_sharp` likewise.
  * `integral_exp_neg_mul`, `integral_exp_neg_mul_Ioi`: the `e^{−at}` integrals in mathlib form.

  FINDINGS. All true as stated, none vacuous. The factor `2` in `LT_tail_bound`,
  `LT_tail_bound'`, `tailmaj`, `gfull_tail` is the usual Re/Im artifact of `Cintf_mod_le2`;
  the sharp constant is `1`. In `LT_tail_bound`, `0 ≤ T` is unused (`‖f‖ ≤ B` holds for all
  real `t` in the Rocq section). The header's "next: identify `g` with `Φ(z+1)/(z+1) − 1/z`"
  is not in this file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSeries
import TDLean.Spectral.RiemannInt
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.PerronBound
import TDLean.Spectral.PerronEdge
import TDLean.Newman.Laplace

namespace TDLean.Spectral.LaplaceFull

open Filter Topology Set MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.CExpKernel
  TDLean.Spectral.RiemannInt

/-! ## Part 1: small convergence helpers -/

/-- ORACLE: spectral-theory/LaplaceFull.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/LaplaceFull.v : Un_cv_cscal_R. -/
theorem Un_cv_cscal_R (u : ℕ → ℝ) (l a : ℝ) (Hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun k => a * u k) atTop (𝓝 (a * l)) := Hu.const_mul a

/-- ORACLE: spectral-theory/LaplaceFull.v : cv_infty_scal_pos. -/
theorem cv_infty_scal_pos (c : ℝ) (Hc : 0 < c) (u : ℕ → ℝ) (Hu : Tendsto u atTop atTop) :
    Tendsto (fun k => c * u k) atTop atTop := Hu.const_mul_atTop Hc

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_neg_cv0. -/
theorem exp_neg_cv0 (u : ℕ → ℝ) (Hu : Tendsto u atTop atTop) :
    Tendsto (fun k => Real.exp (-u k)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp Hu

/-! ## The exponential integral `∫_A^B e^{−at} dt` -/

/-- ORACLE: spectral-theory/LaplaceFull.v : neg_lin_deriv. -/
theorem neg_lin_deriv (a x : ℝ) : HasDerivAt (fun t => -(a * t)) (-a) x := by
  simpa using ((hasDerivAt_id x).const_mul a).neg

theorem continuous_exp_neg_scaled (a : ℝ) : Continuous fun t => Real.exp (-(a * t)) := by
  fun_prop

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_neg_scaled_cont. -/
theorem exp_neg_scaled_cont (a x : ℝ) : continuity_pt (fun t => Real.exp (-(a * t))) x :=
  (continuity_pt_iff _ _).2 (continuous_exp_neg_scaled a).continuousAt

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_scaled_deriv. -/
theorem exp_scaled_deriv (a x : ℝ) (Ha : a ≠ 0) :
    HasDerivAt (fun t => -a⁻¹ * Real.exp (-(a * t))) (Real.exp (-(a * x))) x := by
  have h := ((neg_lin_deriv a x).exp).const_mul (-a⁻¹)
  convert h using 1
  field_simp

/-- `∫_A^B e^{−at} dt = (e^{−aA} − e^{−aB})/a` for `a ≠ 0`, any `A, B`. -/
theorem integral_exp_neg_mul (a A B : ℝ) (Ha : a ≠ 0) :
    ∫ t in A..B, Real.exp (-(a * t)) = (Real.exp (-(a * A)) - Real.exp (-(a * B))) / a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => exp_scaled_deriv a x Ha)
    ((continuous_exp_neg_scaled a).intervalIntegrable _ _)]
  field_simp
  ring

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_int_AB.
`∫_A^B e^{−at} dt = (e^{−aA} − e^{−aB})/a` (`a > 0`, `A ≤ B`), every Riemann witness. -/
theorem exp_int_AB (a A B : ℝ) (Ha : 0 < a) (_Hab : A ≤ B)
    (pr : Riemann_integrable (fun t => Real.exp (-(a * t))) A B) :
    RiemannInt pr = (Real.exp (-(a * A)) - Real.exp (-(a * B))) / a := by
  rw [RiemannInt_eq, integral_exp_neg_mul a A B Ha.ne']

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_improper_tail.
`(e^{−aA} − e^{−aT_k})/a → e^{−aA}/a` as `T_k → ∞` (`a > 0`). -/
theorem exp_improper_tail (a A : ℝ) (Ha : 0 < a) (Tn : ℕ → ℝ) (HTn : Tendsto Tn atTop atTop) :
    Tendsto (fun k => (Real.exp (-(a * A)) - Real.exp (-(a * Tn k))) / a) atTop
      (𝓝 (Real.exp (-(a * A)) / a)) := by
  have h := ((exp_neg_cv0 _ (cv_infty_scal_pos a Ha Tn HTn)).const_sub
    (Real.exp (-(a * A)))).div_const a
  simpa using h

/-- mathlib form of the improper integral: `∫_{(A, ∞)} e^{−at} dt = e^{−aA}/a`, `a > 0`. -/
theorem integral_exp_neg_mul_Ioi (a A : ℝ) (Ha : 0 < a) :
    ∫ t in Ioi A, Real.exp (-(a * t)) = Real.exp (-(a * A)) / a := by
  have h := integral_exp_mul_Ioi (neg_neg_iff_pos.2 Ha) A
  simp only [neg_mul] at h
  rw [h, neg_div_neg_eq]

/-- ORACLE: spectral-theory/LaplaceFull.v : Bexp_cont. -/
theorem Bexp_cont (Bc a x : ℝ) : continuity_pt (fun t => Bc * Real.exp (-(a * t))) x :=
  (continuity_pt_iff _ _).2 (continuous_const.mul (continuous_exp_neg_scaled a)).continuousAt

/-- `∫_A^B Bc e^{−at} dt = Bc (e^{−aA} − e^{−aB})/a`, `a ≠ 0`, mathlib form. -/
theorem integral_Bexp (Bc a A B : ℝ) (Ha : a ≠ 0) :
    ∫ t in A..B, Bc * Real.exp (-(a * t))
      = Bc * (Real.exp (-(a * A)) - Real.exp (-(a * B))) / a := by
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul a A B Ha, mul_div_assoc]

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_int_AB_scaled. -/
theorem exp_int_AB_scaled (Bc a A B0 : ℝ) (Ha : 0 < a) (_Hab : A ≤ B0)
    (pr : Riemann_integrable (fun t => Bc * Real.exp (-(a * t))) A B0) :
    RiemannInt pr = Bc * (Real.exp (-(a * A)) - Real.exp (-(a * B0))) / a := by
  rw [RiemannInt_eq, integral_Bexp Bc a A B0 Ha.ne']

/-! ## Part 2: the truncated Laplace transform and its tail bound -/

section FullLaplace

variable (f : ℝ → ℂ) (B : ℝ)

/-- ORACLE: spectral-theory/LaplaceFull.v : B_nonneg. -/
theorem B_nonneg (Hfb : ∀ t, ‖f t‖ ≤ B) : 0 ≤ B := (norm_nonneg _).trans (Hfb 0)

/-- ORACLE: spectral-theory/LaplaceFull.v : lint. The integrand `f(t) e^{−zt}`. -/
noncomputable def lint (z : ℂ) (t : ℝ) : ℂ := f t * cexpzt (-z) t

/-- ORACLE: spectral-theory/LaplaceFull.v : lint_cont. -/
theorem lint_cont (Hfc : Continuous f) (z : ℂ) : Continuous (lint f z) :=
  Hfc.mul (Ccont_cexpzt (-z))

/-- ORACLE: spectral-theory/LaplaceFull.v : LT. `g_T(z) = ∫_0^T f(t) e^{−zt} dt`. -/
noncomputable def LT (z : ℂ) (T : ℝ) : ℂ := ∫ t in (0 : ℝ)..T, lint f z t

/-- Bridge to Rocq's `Cintf`. -/
theorem LT_eq_Cintf (Hfc : Continuous f) (z : ℂ) (T : ℝ) :
    LT f z T = CIntegral2.Cintf (lint f z) 0 T :=
  (CIntegral2.Cintf_eq ((CIntegral2.Ccont_iff _).2 (lint_cont f Hfc z)) 0 T).symm

/-- `LT` is Newman's truncated Laplace transform `TDLean.Newman.gT`. -/
theorem LT_eq_gT (z : ℂ) (T : ℝ) : LT f z T = TDLean.Newman.gT f T z := by
  simp only [LT, lint, cexpzt, TDLean.Newman.gT, neg_mul]

theorem norm_lint_le (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (t : ℝ) :
    ‖lint f z t‖ ≤ B * Real.exp (-(z.re * t)) := by
  rw [lint, norm_mul, Cmod_cexpzt, Complex.neg_re, neg_mul]
  exact mul_le_mul_of_nonneg_right (Hfb t) (Real.exp_pos _).le

/-- **Sharp tail bound** (constant `1`, any real `T ≤ T'`):
`‖LT z T' − LT z T‖ ≤ B (e^{−xT} − e^{−xT'})/x`, `x = Re z > 0`. -/
theorem LT_tail_bound_sharp (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (T T' : ℝ)
    (Hx : 0 < z.re) (HTT' : T ≤ T') :
    ‖LT f z T' - LT f z T‖
      ≤ B * (Real.exp (-(z.re * T)) - Real.exp (-(z.re * T'))) / z.re := by
  have hc := lint_cont f Hfc z
  rw [LT, LT, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← integral_Bexp B z.re T T' Hx.ne']
  exact intervalIntegral.norm_integral_le_of_norm_le HTT'
    (Eventually.of_forall fun t _ => norm_lint_le f B Hfb z t)
    ((continuous_const.mul (continuous_exp_neg_scaled _)).intervalIntegrable _ _)

/-- ORACLE: spectral-theory/LaplaceFull.v : LT_tail_bound.
`‖LT z T' − LT z T‖ ≤ 2 B (e^{−xT} − e^{−xT'})/x` (sharp: `LT_tail_bound_sharp`). -/
theorem LT_tail_bound (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (T T' : ℝ)
    (Hx : 0 < z.re) (_HT : 0 ≤ T) (HTT' : T ≤ T') :
    ‖LT f z T' - LT f z T‖
      ≤ 2 * (B * (Real.exp (-(z.re * T)) - Real.exp (-(z.re * T'))) / z.re) := by
  have h := LT_tail_bound_sharp f B Hfc Hfb z T T' Hx HTT'
  have h0 := (norm_nonneg _).trans h
  linarith

/-- ORACLE: spectral-theory/LaplaceFull.v : LT_tail_bound'.
`‖LT z T' − LT z T‖ ≤ 2 B e^{−xT}/x`. -/
theorem LT_tail_bound' (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (T T' : ℝ)
    (Hx : 0 < z.re) (HT : 0 ≤ T) (HTT' : T ≤ T') :
    ‖LT f z T' - LT f z T‖ ≤ 2 * (B * Real.exp (-(z.re * T)) / z.re) := by
  refine (LT_tail_bound f B Hfc Hfb z T T' Hx HT HTT').trans ?_
  have hB := B_nonneg f B Hfb
  have := Real.exp_pos (-(z.re * T'))
  gcongr
  linarith

/-! ## Part 3: the full transform -/

/-- ORACLE: spectral-theory/LaplaceFull.v : exp_le. -/
theorem exp_le (a b : ℝ) (Hab : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 Hab

/-- ORACLE: spectral-theory/LaplaceFull.v : cv_infty_INR_loc. -/
theorem cv_infty_INR_loc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/LaplaceFull.v : tailmaj. `2 B e^{−(Re z) n}/Re z`. -/
noncomputable def tailmaj (z : ℂ) (n : ℕ) : ℝ := 2 * (B * Real.exp (-(z.re * n)) / z.re)

/-- ORACLE: spectral-theory/LaplaceFull.v : tailmaj_nonneg. -/
theorem tailmaj_nonneg (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (n : ℕ) (Hz : 0 < z.re) :
    0 ≤ tailmaj B z n := by
  have := B_nonneg f B Hfb
  unfold tailmaj; positivity

/-- ORACLE: spectral-theory/LaplaceFull.v : tailmaj_cv0. -/
theorem tailmaj_cv0 (z : ℂ) (Hz : 0 < z.re) : Tendsto (tailmaj B z) atTop (𝓝 0) := by
  have h := exp_neg_cv0 _ (cv_infty_scal_pos z.re Hz _ cv_infty_INR_loc)
  have h2 := ((h.const_mul B).div_const z.re).const_mul 2
  simpa [tailmaj] using h2

/-- ORACLE: spectral-theory/LaplaceFull.v : tailmaj_dec. -/
theorem tailmaj_dec (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (m n : ℕ) (Hz : 0 < z.re) (Hnm : n ≤ m) :
    tailmaj B z m ≤ tailmaj B z n := by
  have hB := B_nonneg f B Hfb
  unfold tailmaj
  gcongr

/-- ORACLE: spectral-theory/LaplaceFull.v : Lseq_close_sym. -/
theorem Lseq_close_sym (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (m n : ℕ)
    (Hz : 0 < z.re) : ‖LT f z m - LT f z n‖ ≤ tailmaj B z (min m n) := by
  rcases le_total n m with h | h
  · rw [min_eq_right h]
    exact LT_tail_bound' f B Hfc Hfb z n m Hz n.cast_nonneg (Nat.cast_le.2 h)
  · rw [min_eq_left h, norm_sub_rev]
    exact LT_tail_bound' f B Hfc Hfb z m n Hz m.cast_nonneg (Nat.cast_le.2 h)

/-- The integrand is Lebesgue integrable on every `(a, ∞)` when `Re z > 0`. -/
theorem integrableOn_lint (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re)
    (a : ℝ) : IntegrableOn (lint f z) (Ioi a) := by
  have hg : IntegrableOn (fun t => B * Real.exp (-(z.re * t))) (Ioi a) := by
    have h := (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 Hz) a).const_mul B
    simpa only [neg_mul] using h
  exact hg.mono' (lint_cont f Hfc z).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_lint_le f B Hfb z t)

/-- ORACLE: spectral-theory/LaplaceFull.v : gfull. The full Laplace transform
`∫_0^∞ f(t) e^{−zt} dt` (mathlib's integral over `(0, ∞)`; `gfull_cv` shows it is Rocq's
limit of `LT z n` when `Re z > 0`). -/
noncomputable def gfull (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), lint f z t

theorem gfull_eq_integral (z : ℂ) :
    gfull f z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * t) := by
  simp only [gfull, lint, cexpzt]

/-- ORACLE: spectral-theory/LaplaceFull.v : gfull_cv. `LT z n → gfull z` (`Re z > 0`). -/
theorem gfull_cv (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun n : ℕ => LT f z n) atTop (𝓝 (gfull f z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_lint f B Hfc Hfb z Hz 0)
    cv_infty_INR_loc

/-- ORACLE: spectral-theory/LaplaceFull.v : Lseq_Re_cauchy. -/
theorem Lseq_Re_cauchy (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re) :
    CauchySeq fun n : ℕ => (LT f z n).re :=
  ((Complex.continuous_re.tendsto _).comp (gfull_cv f B Hfc Hfb z Hz)).cauchySeq

/-- ORACLE: spectral-theory/LaplaceFull.v : Lseq_Im_cauchy. -/
theorem Lseq_Im_cauchy (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re) :
    CauchySeq fun n : ℕ => (LT f z n).im :=
  ((Complex.continuous_im.tendsto _).comp (gfull_cv f B Hfc Hfb z Hz)).cauchySeq

/-- **Sharp full tail bound** (Newman's `norm_laplaceTail_le`):
`‖gfull z − LT z T‖ ≤ B e^{−xT}/x` for `x = Re z > 0`, `T ≥ 0`. -/
theorem gfull_tail_sharp (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re)
    (T : ℝ) (HT : 0 ≤ T) :
    ‖gfull f z - LT f z T‖ ≤ B * Real.exp (-(z.re * T)) / z.re := by
  have hint := integrableOn_lint f B Hfc Hfb z Hz
  have hint' : ∀ a, IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * t)) (Ioi a) := by
    intro a
    have e : lint f z = fun t : ℝ => f t * Complex.exp (-z * t) := by
      funext t; simp only [lint, cexpzt]
    rw [← e]; exact hint a
  rw [LT_eq_gT, TDLean.Newman.sub_gT_eq_tail (g := gfull f) HT (gfull_eq_integral f z)
    (hint' 0)]
  have h := TDLean.Newman.norm_laplaceTail_le (fun t _ => Hfb t) Hz HT (hint' T)
  simpa only [neg_mul] using h

/-- ORACLE: spectral-theory/LaplaceFull.v : gfull_tail.
`‖g(z) − g_T(z)‖ ≤ 2 B e^{−(Re z) T}/Re z` for `Re z > 0`, `T ≥ 0` (sharp: `gfull_tail_sharp`). -/
theorem gfull_tail (Hfc : Continuous f) (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re)
    (T : ℝ) (HT : 0 ≤ T) :
    ‖gfull f z - LT f z T‖ ≤ 2 * (B * Real.exp (-(z.re * T)) / z.re) := by
  have h := gfull_tail_sharp f B Hfc Hfb z Hz T HT
  have h0 := (norm_nonneg _).trans h
  linarith

end FullLaplace

end TDLean.Spectral.LaplaceFull
