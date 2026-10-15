/-
  TDLean.Spectral.LogGeomSeries

  ORACLE: spectral-theory/LogGeomSeries.v

  WHAT IS PROVED. The log-series
  `Σ_{k≥1} r^k cos(kθ)/k = −½ ln(1 − 2r cos θ + r²)` for `0 ≤ r < 1` (`log_geom_series`).
  Rocq route (all ingredients ported): the partial sums `lsum θ N` are differentiable with
  derivative `ldsum θ N` (`lsum_deriv`), the real part of `e^{iθ} Σ_{k≤N} w^k`,
  `w = t e^{iθ}` (`ldsum_closed`); the geometric remainder gives
  `|ldsum θ N t − gp θ t| ≤ |t|^{N+1}/(1 − |t|)` (`remainder_bound`), hence uniform convergence
  on balls of radius `< 1` (`logCVU`); `−½ ln(1 − 2t cos θ + t²)` has derivative `gp θ t`
  (`G_deriv`). All 26 Rocq results (and the definitions `lterm`, `ldterm`, `lsum`, `ldsum`,
  `cw`, `gp`, `Flim`) are ported.

  TRANSCRIPTION. `C`, `Re`, `Cadd`, `Cmul`, `Cinv`, `Cminus`, `C1` are `ℂ`, `.re`, `+`, `*`,
  `⁻¹`, `-`, `1` (`ComplexField.toComplex`); `Cmod` is `‖·‖`; `Cexp θ` is `exp (θ I)`
  (`EulerFormula.Cexp_eq`); `Cpow`, `Csum f n` are `^`, `Σ_{k ∈ range n}`; `sum_f_R0 f N` is
  `Σ_{k ∈ range (N+1)}` (`CoqReals.sum_f_R0_eq`); `Un_cv` is `Tendsto · atTop (𝓝 ·)`;
  `derivable_pt_lim` is `HasDerivAt`; Rocq `CVU fn f 0 ρ` (with `Boule 0 ρ`) is
  `TendstoUniformlyOn fn f atTop (ball 0 ρ)`; `ln` is `Real.log` (`CoqReals.ln_of_pos`: the
  argument `1 − 2t cos θ + t²` is `> 0` for `|t| < 1`, `quad_pos`). Rocq's sigma types
  (`geomS_cv`, `lsum_cv`) become existentials, with the limit made explicit for `geomS_cv`.

  MATHLIB IDENTIFICATION. `log_geom_series` is the real part of mathlib's
  `Complex.hasSum_taylorSeries_neg_log` (`Σ z^n/n = −log(1 − z)`, `‖z‖ < 1`) at `z = r e^{iθ}`,
  with `(−log(1 − r e^{iθ})).re = −½ log(1 − 2r cos θ + r²)` (`neg_log_re`). The proof here
  takes that route; it gives `hasSum_log_geom` and `log_geom_series_abs` for all `|r| < 1`,
  and `Flim_eq` (the Rocq `Flim` is the closed form on `(−1, 1)`).

  FINDINGS. True as stated, not vacuous. The hypothesis `0 ≤ r` is superfluous: the identity
  holds for `−1 < r < 1` (`log_geom_series_abs`). `Re_Cadd`, `Re_Cminus`, `Cmod_Cexp`,
  `Un_cv_const`, `Un_cv_ext`, `pow_cv0` are mathlib one-liners.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace TDLean.Spectral.LogGeomSeries

open Real Filter Topology Finset
open Complex (I exp normSq)

/-! ## 1. Partial sums and their derivatives -/

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : lterm. `cos((k+1)θ)/(k+1) · t^{k+1}`. -/
noncomputable def lterm (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.cos (((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1)

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : ldterm. `cos((k+1)θ) · t^k`. -/
noncomputable def ldterm (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ := Real.cos (((k + 1 : ℕ) : ℝ) * θ) * t ^ k

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : lsum. -/
noncomputable def lsum (θ : ℝ) (N : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range (N + 1), lterm θ k t

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : ldsum. -/
noncomputable def ldsum (θ : ℝ) (N : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range (N + 1), ldterm θ k t

/-- ORACLE: spectral-theory/LogGeomSeries.v : lterm_deriv. -/
theorem lterm_deriv (θ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => lterm θ k u) (ldterm θ k t) t := by
  have h := (hasDerivAt_pow (k + 1) t).const_mul
    (Real.cos (((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ))
  unfold lterm ldterm
  convert h using 1
  rw [Nat.add_sub_cancel]
  have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- ORACLE: spectral-theory/LogGeomSeries.v : lsum_deriv. -/
theorem lsum_deriv (θ : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun u => lsum θ N u) (ldsum θ N t) t := by
  unfold lsum ldsum
  exact HasDerivAt.fun_sum fun k _ => lterm_deriv θ k t

/-! ## 2. Complex closed form of the derivative partial sum -/

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : cw. `w = t e^{iθ}`. -/
noncomputable def cw (t θ : ℝ) : ℂ := (t : ℂ) * exp (θ * I)

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : gp.
`(cos θ − t)/(1 − 2t cos θ + t²)`. -/
noncomputable def gp (θ t : ℝ) : ℝ := (Real.cos θ - t) / (1 - 2 * t * Real.cos θ + t ^ 2)

/-- ORACLE: spectral-theory/LogGeomSeries.v : Re_Cadd. -/
theorem Re_Cadd (a b : ℂ) : (a + b).re = a.re + b.re := Complex.add_re a b

/-- ORACLE: spectral-theory/LogGeomSeries.v : Re_Cminus. -/
theorem Re_Cminus (a b : ℂ) : (a - b).re = a.re - b.re := Complex.sub_re a b

/-- ORACLE: spectral-theory/LogGeomSeries.v : Cmod_Cexp. `|e^{iθ}| = 1`. -/
theorem Cmod_Cexp (θ : ℝ) : ‖exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- ORACLE: spectral-theory/LogGeomSeries.v : Cmod_cw. `|w| = |t|`. -/
theorem Cmod_cw (t θ : ℝ) : ‖cw t θ‖ = |t| := by
  rw [cw, norm_mul, Cmod_Cexp, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- ORACLE: spectral-theory/LogGeomSeries.v : cw_ne_C1. -/
theorem cw_ne_C1 (t θ : ℝ) (ht : |t| < 1) : cw t θ ≠ 1 := by
  intro h
  have := Cmod_cw t θ
  rw [h, norm_one] at this
  linarith

/-- ORACLE: spectral-theory/LogGeomSeries.v : cw_pow. `w^k = t^k e^{ikθ}`. -/
theorem cw_pow (t θ : ℝ) (k : ℕ) :
    cw t θ ^ k = ((t ^ k : ℝ) : ℂ) * exp (((k : ℝ) * θ : ℝ) * I) := by
  rw [cw, mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

theorem cw_re (t θ : ℝ) : (cw t θ).re = t * Real.cos θ := by
  rw [cw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem cw_im (t θ : ℝ) : (cw t θ).im = t * Real.sin θ := by
  rw [cw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- ORACLE: spectral-theory/LogGeomSeries.v : ldterm_Re. `ldterm = Re(e^{iθ} w^k)`. -/
theorem ldterm_Re (θ : ℝ) (k : ℕ) (t : ℝ) : ldterm θ k t = (exp (θ * I) * cw t θ ^ k).re := by
  rw [cw_pow, mul_left_comm, ← Complex.exp_add, ← add_mul, Complex.re_ofReal_mul,
    show ((θ : ℂ) + ((k * θ : ℝ) : ℂ)) = ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, ldterm, mul_comm]

/-- ORACLE: spectral-theory/LogGeomSeries.v : Re_Csum_S. -/
theorem Re_Csum_S (f : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ range (N + 1), f k).re = ∑ k ∈ range (N + 1), (f k).re := Complex.re_sum _ _

/-- ORACLE: spectral-theory/LogGeomSeries.v : Cmul_Csum. -/
theorem Cmul_Csum (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    c * ∑ k ∈ range N, f k = ∑ k ∈ range N, c * f k := mul_sum _ _ _

/-- ORACLE: spectral-theory/LogGeomSeries.v : ldsum_closed.
`ldsum θ N t = Re(e^{iθ} Σ_{k≤N} w^k)`. -/
theorem ldsum_closed (θ : ℝ) (N : ℕ) (t : ℝ) :
    ldsum θ N t = (exp (θ * I) * ∑ k ∈ range (N + 1), cw t θ ^ k).re := by
  rw [Cmul_Csum, Re_Csum_S, ldsum]
  exact sum_congr rfl fun k _ => ldterm_Re θ k t

/-- `normSq (1 − w) = 1 − 2t cos θ + t²`. -/
theorem normSq_one_sub_cw (t θ : ℝ) :
    normSq (1 - cw t θ) = 1 - 2 * t * Real.cos θ + t ^ 2 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cw_re, cw_im, Complex.one_re,
    Complex.one_im]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination t ^ 2 * this

/-- `1 − 2t cos θ + t² > 0` for `|t| < 1`. -/
theorem quad_pos (t θ : ℝ) (ht : |t| < 1) : 0 < 1 - 2 * t * Real.cos θ + t ^ 2 := by
  rw [← normSq_one_sub_cw]
  exact Complex.normSq_pos.2 (sub_ne_zero.2 (cw_ne_C1 t θ ht).symm)

/-- ORACLE: spectral-theory/LogGeomSeries.v : gp_eq. `Re(e^{iθ}/(1 − w)) = gp θ t`. -/
theorem gp_eq (θ t : ℝ) (ht : |t| < 1) : (exp (θ * I) * (1 - cw t θ)⁻¹).re = gp θ t := by
  have hD := quad_pos t θ ht
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, normSq_one_sub_cw, Complex.sub_re,
    Complex.sub_im, cw_re, cw_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, gp]
  have key : Real.cos θ * (1 - t * Real.cos θ) - Real.sin θ * (t * Real.sin θ)
      = Real.cos θ - t := by
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (-t) * this
  rw [← key]
  ring

/-- ORACLE: spectral-theory/LogGeomSeries.v : remainder_C.
`e^{iθ} Σ_{k≤N} w^k − e^{iθ}/(1 − w) = e^{iθ} w^{N+1}/(w − 1)`. -/
theorem remainder_C (θ t : ℝ) (N : ℕ) (ht : |t| < 1) :
    exp (θ * I) * ∑ k ∈ range (N + 1), cw t θ ^ k - exp (θ * I) * (1 - cw t θ)⁻¹
      = exp (θ * I) * cw t θ ^ (N + 1) * (cw t θ - 1)⁻¹ := by
  have hne := cw_ne_C1 t θ ht
  have h1 : cw t θ - 1 ≠ 0 := sub_ne_zero.2 hne
  have h2 : 1 - cw t θ ≠ 0 := sub_ne_zero.2 hne.symm
  rw [geom_sum_eq hne]
  field_simp
  ring

/-- ORACLE: spectral-theory/LogGeomSeries.v : ldsum_minus_gp. -/
theorem ldsum_minus_gp (θ t : ℝ) (N : ℕ) (ht : |t| < 1) :
    ldsum θ N t - gp θ t = (exp (θ * I) * cw t θ ^ (N + 1) * (cw t θ - 1)⁻¹).re := by
  rw [ldsum_closed, ← gp_eq θ t ht, ← Re_Cminus, remainder_C θ t N ht]

/-- ORACLE: spectral-theory/LogGeomSeries.v : remainder_bound.
`|ldsum θ N t − gp θ t| ≤ |t|^{N+1}/(1 − |t|)`. -/
theorem remainder_bound (θ t : ℝ) (N : ℕ) (ht : |t| < 1) :
    |ldsum θ N t - gp θ t| ≤ |t| ^ (N + 1) / (1 - |t|) := by
  rw [ldsum_minus_gp θ t N ht]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hden : 1 - |t| ≤ ‖cw t θ - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cw t θ)
    rw [norm_one, Cmod_cw, norm_sub_rev] at this
    exact this
  have hpos : 0 < 1 - |t| := by linarith
  rw [norm_mul, norm_mul, Cmod_Cexp, one_mul, norm_pow, Cmod_cw, norm_inv, ← div_eq_mul_inv]
  gcongr

/-! ## 3. Convergence atoms -/

/-- ORACLE: spectral-theory/LogGeomSeries.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/LogGeomSeries.v : Un_cv_ext. -/
theorem Un_cv_ext (u v : ℕ → ℝ) (L : ℝ) (he : ∀ n, u n = v n)
    (h : Tendsto u atTop (𝓝 L)) : Tendsto v atTop (𝓝 L) :=
  h.congr he

/-- ORACLE: spectral-theory/LogGeomSeries.v : geomS_cv.
`Σ_{k≤N} q^{k+1} → q/(1 − q)` for `|q| < 1` (Rocq: some limit exists). -/
theorem geomS_cv (q : ℝ) (hq : |q| < 1) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), q ^ (k + 1)) atTop (𝓝 (q * (1 - q)⁻¹)) := by
  have h := ((hasSum_geometric_of_abs_lt_one hq).mul_left q).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  simp [Function.comp, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/LogGeomSeries.v : lsum_0. -/
theorem lsum_0 (θ : ℝ) (N : ℕ) : lsum θ N 0 = 0 := by
  simp [lsum, lterm]

/-- ORACLE: spectral-theory/LogGeomSeries.v : pow_cv0. -/
theorem pow_cv0 (x : ℝ) (hx : |x| < 1) : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx

/-! ## 4. Uniform convergence and the derivative of the closed form -/

/-- ORACLE: spectral-theory/LogGeomSeries.v : logCVU.
`ldsum θ N → gp θ` uniformly on the ball `|t| < ρ`, `ρ < 1`. -/
theorem logCVU (θ ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ < 1) :
    TendstoUniformlyOn (fun N => ldsum θ N) (gp θ) atTop (Metric.ball 0 ρ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcv : Tendsto (fun n : ℕ => ρ ^ (n + 1) / (1 - ρ)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - ρ)
    simpa using this
  filter_upwards [hcv.eventually (gt_mem_nhds hε)] with n hn y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt ((remainder_bound θ y n (by linarith)).trans ?_) hn
  have h1 : 0 < 1 - ρ := by linarith
  gcongr

/-- ORACLE: spectral-theory/LogGeomSeries.v : G_deriv.
`d/dt [−½ ln(1 − 2t cos θ + t²)] = gp θ t` for `|t| < 1`. -/
theorem G_deriv (θ y : ℝ) (hy : |y| < 1) :
    HasDerivAt (fun t => -2⁻¹ * Real.log (1 - 2 * t * Real.cos θ + t ^ 2)) (gp θ y) y := by
  have hD := quad_pos y θ hy
  have hq : HasDerivAt (fun t => 1 - 2 * t * Real.cos θ + t ^ 2)
      (-(2 * Real.cos θ) + 2 * y) y := by
    have := ((hasDerivAt_id y).mul_const (2 * Real.cos θ)).const_sub 1 |>.add
      (hasDerivAt_pow 2 y)
    convert this using 1
    · funext t; simp; ring
    · simp
  have h := (hq.log hD.ne').const_mul (-2⁻¹ : ℝ)
  convert h using 1
  rw [gp]
  field_simp
  ring

/-! ## 5. The log-series -/

/-- `(−log(1 − r e^{iθ})).re = −½ log(1 − 2r cos θ + r²)` for every real `r`. -/
theorem neg_log_re (r θ : ℝ) :
    (-Complex.log (1 - cw r θ)).re = -2⁻¹ * Real.log (1 - 2 * r * Real.cos θ + r ^ 2) := by
  rw [Complex.neg_re, Complex.log_re, Complex.norm_def, normSq_one_sub_cw,
    Real.log_sqrt (by rw [← normSq_one_sub_cw]; exact Complex.normSq_nonneg _)]
  ring

/-- **The log-series as a `HasSum`**, for every `|r| < 1`:
`Σ_{k≥0} cos((k+1)θ)/(k+1) · r^{k+1} = −½ log(1 − 2r cos θ + r²)`. -/
theorem hasSum_log_geom (θ r : ℝ) (hr : |r| < 1) :
    HasSum (fun k => lterm θ k r) (-2⁻¹ * Real.log (1 - 2 * r * Real.cos θ + r ^ 2)) := by
  have hz : ‖cw r θ‖ < 1 := by rw [Cmod_cw]; exact hr
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  rw [neg_log_re] at h
  have e : ∀ n : ℕ, (cw r θ ^ n / (n : ℂ)).re = Real.cos ((n : ℝ) * θ) / n * r ^ n := by
    intro n
    rw [cw_pow, show ((r ^ n : ℝ) : ℂ) * exp (((n * θ : ℝ) : ℂ) * I) / (n : ℂ)
        = ((r ^ n / n : ℝ) : ℂ) * exp (((n * θ : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  simp only [e] at h
  have h' := (hasSum_nat_add_iff' 1).2 h
  simpa [lterm] using h'

/-- **The log-series** for every `−1 < r < 1`. -/
theorem log_geom_series_abs (θ r : ℝ) (hr : |r| < 1) :
    Tendsto (fun N => lsum θ N r) atTop
      (𝓝 (-2⁻¹ * Real.log (1 - 2 * r * Real.cos θ + r ^ 2))) :=
  ((hasSum_log_geom θ r hr).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ => rfl

/-- ORACLE: spectral-theory/LogGeomSeries.v : log_geom_series.
**`Σ_{k≥1} r^k cos(kθ)/k = −½ ln(1 − 2r cos θ + r²)`** for `0 ≤ r < 1`. -/
theorem log_geom_series (θ r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    Tendsto (fun N => lsum θ N r) atTop
      (𝓝 (-2⁻¹ * Real.log (1 - 2 * r * Real.cos θ + r ^ 2))) :=
  log_geom_series_abs θ r (by rw [abs_of_nonneg hr.1]; exact hr.2)

/-- The Rocq form with `CoqReals.ln` (the argument is positive, so `ln = Real.log`). -/
theorem log_geom_series_ln (θ r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    CoqReals.Un_cv (fun N => lsum θ N r)
      (-2⁻¹ * CoqReals.ln (1 - 2 * r * Real.cos θ + r ^ 2)) := by
  rw [CoqReals.Un_cv_iff,
    CoqReals.ln_of_pos (quad_pos r θ (by rw [abs_of_nonneg hr.1]; exact hr.2))]
  exact log_geom_series θ r hr

/-- ORACLE: spectral-theory/LogGeomSeries.v : lsum_cv.
The antiderivative series converges for `|t| < 1`. -/
theorem lsum_cv (θ t : ℝ) (ht : |t| < 1) : ∃ L, Tendsto (fun N => lsum θ N t) atTop (𝓝 L) :=
  ⟨_, log_geom_series_abs θ t ht⟩

/-- ORACLE (definition): spectral-theory/LogGeomSeries.v : Flim.
The limit of `lsum θ · y` for `|y| < 1`, and `0` otherwise. -/
noncomputable def Flim (θ y : ℝ) : ℝ :=
  if h : |y| < 1 then Classical.choose (lsum_cv θ y h) else 0

/-- ORACLE: spectral-theory/LogGeomSeries.v : Flim_cv. -/
theorem Flim_cv (θ y : ℝ) (hy : |y| < 1) :
    Tendsto (fun N => lsum θ N y) atTop (𝓝 (Flim θ y)) := by
  rw [Flim, dif_pos hy]
  exact Classical.choose_spec (lsum_cv θ y hy)

/-- `Flim` is the closed form on `(−1, 1)`. -/
theorem Flim_eq (θ y : ℝ) (hy : |y| < 1) :
    Flim θ y = -2⁻¹ * Real.log (1 - 2 * y * Real.cos θ + y ^ 2) :=
  tendsto_nhds_unique (Flim_cv θ y hy) (log_geom_series_abs θ y hy)

end TDLean.Spectral.LogGeomSeries
