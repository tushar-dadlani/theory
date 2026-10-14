/-
  TDLean.Spectral.GaussPeriodDeriv

  ORACLE: spectral-theory/GaussPeriodDeriv.v

  WHAT IS PROVED. The periodised Gaussian `Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}`
  (`GaussPeriodTotal.GTheta`, `t > 0`) is differentiable in `x`, with the termwise derivative
    `Θ_t'(x) = ∑_{n∈ℤ} −2πt(x+n) e^{−π(x+n)²t}`   (`GTheta_C1`),
  hence continuous (`GTheta_cont`). Route, as in Rocq: each derivative partial sum is the
  derivative of the partial sum (`dgR`, `dgL`, `deriv_sum`, `gTheta_partial_derives`), the
  partial sums converge pointwise (`GaussPeriodTotal.GTheta_spec`), and the derivative partial
  sums converge uniformly on every unit ball (`gTheta_deriv_cvu`) by the per-term geometric
  domination `|−2πt u e^{−πtu²}| ≤ K(x₀)·(e^{−πt/2})ᵏ` (`gRq_ball`, `gLq_ball`, from
  `abs_gauss_bound : |u| e^{−au²} ≤ 1/√a` and the perfect-square bounds `exp_sq_geom_R/L`).
  Part A toolkit: `s_exp_neg_sq_le1`, geometric sums (`geom_sum_closed`, `geom_cv`,
  `geom_mono`, `geom_diff_nonneg`, `geom_window`), `sum_absdom`, the tail estimate
  `geom_tail_est`, `dom_series_cv`, `deriv_sum`, `cont_sum`. Part B: `half_pos`, `wt_*`,
  `KR_*`, `KL_*`, continuity lemmas, `gRq_self`, `gLq_self`, `GTheta1*_spec`, `Hr1`.
  All 42 Rocq results and the 9 definitions ported.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`),
  `continuity` is `Continuous`, `Un_cv (sum_f_R0 f) L` is
  `Tendsto (fun N ↦ ∑ k ∈ range (N+1), f k) atTop (𝓝 L)` (`CoqReals.sum_f_R0_eq`,
  `Un_cv_iff`), `INR (S k)` is `(k : ℝ) + 1` (as in `GaussPeriodization.gL`). The Rocq section
  variable `t` is an explicit argument, and `0 < t` is assumed only where used. Rocq's
  `CVU fn f x r` (stdlib: `∀ ε > 0, ∃ N, ∀ n y, N ≤ n → |y − x| < r → |f y − fn n y| < ε`) is
  stated literally in `gTheta_deriv_cvu`, and as mathlib's `TendstoUniformlyOn` on
  `Metric.ball x₀ 1` in `gTheta_deriv_tendstoUniformlyOn`. Rocq defines `GTheta1R/L` as the
  `proj1_sig` limits of `dom_series_cv`; here they are the `tsum`s, which `GTheta1R_spec`,
  `GTheta1L_spec` prove are those limits.

  MATHLIB IDENTIFICATIONS.
  * `GTheta_C1` is `hasDerivAt_of_tendstoUniformlyOn` (the Rocq `derivable_pt_lim_CVU`).
  * `geom_sum_closed` is `geom_sum_eq`; `geom_cv` is `hasSum_geometric_of_lt_one`;
    `deriv_sum` is `HasDerivAt.sum`; `cont_sum` is `continuous_finset_sum`;
    `dom_series_cv` is also `Summable.of_norm_bounded` (`summable_gRq`, `summable_gLq`).
  * `hasSum_GTheta1_int`: `GTheta1 t x = ∑_{n∈ℤ} −2πt(x+n) e^{−π(x+n)²t}` (`HasSum` over `ℤ`),
    and `deriv_GTheta`: `deriv (GTheta t) = GTheta1 t`.

  FINDINGS. All true as stated; nothing vacuous. `0 < t` is unnecessary for the per-term
  derivatives and continuity (`dgR`, `dgL`, `cont_*`, `gTheta_partial_derives` hold for every
  real `t`), and for `wt_pos`, `wt_nonneg`. The Rocq header's next step (C², the
  removable-singularity localiser) is not in this file. Rocq "no new axioms (classical Reals
  only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodTotal
import TDLean.Spectral.GaussCauchy
import TDLean.Spectral.GaussSubst
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace TDLean.Spectral.GaussPeriodDeriv

open Real Filter Topology Finset
open TDLean.Spectral.GaussPeriodization TDLean.Spectral.GaussPeriodTotal

/-! ## Part A. Analytic helpers -/

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : exp_sq_geom_R. -/
theorem exp_sq_geom_R (a x : ℝ) (m : ℕ) (ha : 0 < a) :
    Real.exp (-(a * (x + m) ^ 2)) ≤ Real.exp (a * (4⁻¹ - x)) * Real.exp (-a) ^ m := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha.le (sq_nonneg (x + m - 2⁻¹))]

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : exp_sq_geom_L. -/
theorem exp_sq_geom_L (a x : ℝ) (m : ℕ) (ha : 0 < a) :
    Real.exp (-(a * (x - ((m : ℝ) + 1)) ^ 2)) ≤
      Real.exp (a * (x - 3 / 4)) * Real.exp (-a) ^ m := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha.le (sq_nonneg (x - m - 2⁻¹))]

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : s_exp_neg_sq_le1. -/
theorem s_exp_neg_sq_le1 (s : ℝ) (_hs : 0 ≤ s) : s * Real.exp (-s ^ 2) ≤ 1 := by
  have h1 : s ≤ Real.exp (s ^ 2) := by
    have := Real.add_one_le_exp (s ^ 2); nlinarith [sq_nonneg (s - 1)]
  calc s * Real.exp (-s ^ 2) ≤ Real.exp (s ^ 2) * Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : abs_gauss_bound.
`|u| e^{−au²} ≤ 1/√a`. -/
theorem abs_gauss_bound (a u : ℝ) (ha : 0 < a) :
    |u| * Real.exp (-(a * u ^ 2)) ≤ (Real.sqrt a)⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  set s := Real.sqrt a * |u| with hs
  have hs0 : 0 ≤ s := mul_nonneg hsa.le (abs_nonneg u)
  have hau : a * u ^ 2 = s ^ 2 := by
    rw [hs, mul_pow, Real.sq_sqrt ha.le, sq_abs]
  have hu : |u| = (Real.sqrt a)⁻¹ * s := by rw [hs]; field_simp
  rw [hau, hu, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hsa.le) (s_exp_neg_sq_le1 s hs0)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_sum_closed. (`geom_sum_eq`.) -/
theorem geom_sum_closed (w : ℝ) (hw : w ≠ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), w ^ k = (1 - w ^ (n + 1)) / (1 - w) := by
  rw [geom_sum_eq hw, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : sum_absdom.
Increments of partial sums are dominated by those of a nonnegative majorant. -/
theorem sum_absdom (f b : ℕ → ℝ) (hfb : ∀ k, |f k| ≤ b k) (hb : ∀ k, 0 ≤ b k) (i j : ℕ) :
    |∑ k ∈ range (i + 1), f k - ∑ k ∈ range (j + 1), f k| ≤
      |∑ k ∈ range (i + 1), b k - ∑ k ∈ range (j + 1), b k| := by
  have key : ∀ i j : ℕ, j ≤ i →
      |∑ k ∈ range (i + 1), f k - ∑ k ∈ range (j + 1), f k| ≤
        |∑ k ∈ range (i + 1), b k - ∑ k ∈ range (j + 1), b k| := by
    intro i j hji
    rw [← Finset.sum_Ico_eq_sub _ (by omega : j + 1 ≤ i + 1),
      ← Finset.sum_Ico_eq_sub _ (by omega : j + 1 ≤ i + 1),
      abs_of_nonneg (Finset.sum_nonneg fun k _ => hb k)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfb k)
  rcases le_total j i with h | h
  · exact key i j h
  · rw [abs_sub_comm, abs_sub_comm (∑ k ∈ range (i + 1), b k)]; exact key j i h

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_cv. -/
theorem geom_cv (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Tendsto (fun n => ∑ k ∈ range (n + 1), w ^ k) atTop (𝓝 (1 - w)⁻¹) :=
  ((hasSum_geometric_of_lt_one hw0 hw1).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_mono. -/
theorem geom_mono (w : ℝ) (hw : 0 ≤ w) (N M : ℕ) :
    ∑ k ∈ range (N + 1), w ^ k ≤ ∑ k ∈ range (N + M + 1), w ^ k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun k _ _ => pow_nonneg hw k

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_diff_nonneg. -/
theorem geom_diff_nonneg (w : ℝ) (hw : 0 ≤ w) (N M : ℕ) :
    0 ≤ ∑ k ∈ range (N + M + 1), w ^ k - ∑ k ∈ range (N + 1), w ^ k :=
  sub_nonneg.2 (geom_mono w hw N M)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_window. -/
theorem geom_window (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) (N M : ℕ) :
    ∑ k ∈ range (N + M + 1), w ^ k - ∑ k ∈ range (N + 1), w ^ k ≤ w ^ (N + 1) / (1 - w) := by
  rw [geom_sum_closed w hw1.ne, geom_sum_closed w hw1.ne, div_sub_div_same]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have := pow_nonneg hw0 (N + M + 1)
  linarith

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : geom_tail_est.
Tail estimate of a geometrically dominated series. -/
theorem geom_tail_est (f : ℕ → ℝ) (L C w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) (hC : 0 ≤ C)
    (hL : Tendsto (fun N => ∑ k ∈ range (N + 1), f k) atTop (𝓝 L))
    (hdom : ∀ k, |f k| ≤ C * w ^ k) (N : ℕ) :
    |L - ∑ k ∈ range (N + 1), f k| ≤ C * w ^ (N + 1) / (1 - w) := by
  have hb : ∀ k, 0 ≤ C * w ^ k := fun k => mul_nonneg hC (pow_nonneg hw0 k)
  have hlim : Tendsto (fun M => |∑ k ∈ range (M + N + 1), f k - ∑ k ∈ range (N + 1), f k|)
      atTop (𝓝 |L - ∑ k ∈ range (N + 1), f k|) :=
    ((hL.comp (tendsto_add_atTop_nat N)).sub_const _).abs
  refine le_of_tendsto' hlim fun M => ?_
  rw [show M + N = N + M from add_comm M N]
  refine (sum_absdom f _ hdom hb (N + M) N).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
    abs_of_nonneg (mul_nonneg hC (geom_diff_nonneg w hw0 N M)), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (geom_window w hw0 hw1 N M) hC

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : dom_series_cv.
A geometrically dominated series converges. -/
theorem dom_series_cv (f : ℕ → ℝ) (C w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) (hC : 0 ≤ C)
    (hdom : ∀ k, |f k| ≤ C * w ^ k) :
    ∃ L, Tendsto (fun N => ∑ k ∈ range (N + 1), f k) atTop (𝓝 L) := by
  have hb : ∀ k, 0 ≤ C * w ^ k := fun k => mul_nonneg hC (pow_nonneg hw0 k)
  refine GaussCauchy.cauchy_dominated_cv _ (fun N => ∑ k ∈ range (N + 1), C * w ^ k)
    (C * (1 - w)⁻¹) (sum_absdom f _ hdom hb) ?_
  simp_rw [← Finset.mul_sum]
  exact (geom_cv w hw0 hw1).const_mul C

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : deriv_sum. (`HasDerivAt.sum`.) -/
theorem deriv_sum (F F' : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ)
    (H : ∀ k, HasDerivAt (F k) (F' k x) x) :
    HasDerivAt (fun s => ∑ k ∈ range (N + 1), F k s) (∑ k ∈ range (N + 1), F' k x) x :=
  HasDerivAt.fun_sum fun k _ => H k

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_sum. -/
theorem cont_sum (F : ℕ → ℝ → ℝ) (N : ℕ) (H : ∀ k, Continuous (F k)) :
    Continuous fun s => ∑ k ∈ range (N + 1), F k s :=
  continuous_finset_sum _ fun k _ => H k

/-! ## Part B. The derivative of `Θ_t` -/

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : gRq. -/
noncomputable def gRq (t x : ℝ) (k : ℕ) : ℝ := -(2 * π * t * (x + k)) * gR t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : gLq. -/
noncomputable def gLq (t x : ℝ) (k : ℕ) : ℝ := -(2 * π * t * (x - ((k : ℝ) + 1))) * gL t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : gTheta_deriv_partial. -/
noncomputable def gTheta_deriv_partial (t x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), gRq t x k + ∑ k ∈ range (N + 1), gLq t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : wt. -/
noncomputable def wt (t : ℝ) : ℝ := Real.exp (-(π * t / 2))

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : KR. -/
noncomputable def KR (t x0 : ℝ) : ℝ :=
  2 * π * t * (Real.sqrt (π * t / 2))⁻¹ * Real.exp (π * t / 2 * (4⁻¹ - x0 + 1))

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : KL. -/
noncomputable def KL (t x0 : ℝ) : ℝ :=
  2 * π * t * (Real.sqrt (π * t / 2))⁻¹ * Real.exp (π * t / 2 * (x0 + 1 / 4))

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : half_pos. -/
theorem half_pos (t : ℝ) (ht : 0 < t) : 0 < π * t / 2 := by have := pi_pos; positivity

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : wt_pos. -/
theorem wt_pos (t : ℝ) : 0 < wt t := Real.exp_pos _

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : wt_nonneg. -/
theorem wt_nonneg (t : ℝ) : 0 ≤ wt t := (wt_pos t).le

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : wt_lt1. -/
theorem wt_lt1 (t : ℝ) (ht : 0 < t) : wt t < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [half_pos t ht])

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : wt_abs_lt1. -/
theorem wt_abs_lt1 (t : ℝ) (ht : 0 < t) : |wt t| < 1 := by
  rw [abs_of_pos (wt_pos t)]; exact wt_lt1 t ht

theorem const_pos (t : ℝ) (ht : 0 < t) : 0 < 2 * π * t * (Real.sqrt (π * t / 2))⁻¹ := by
  have := pi_pos
  have : 0 < Real.sqrt (π * t / 2) := Real.sqrt_pos.2 (half_pos t ht)
  positivity

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : KR_pos. -/
theorem KR_pos (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 < KR t x0 :=
  mul_pos (const_pos t ht) (Real.exp_pos _)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : KL_pos. -/
theorem KL_pos (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 < KL t x0 :=
  mul_pos (const_pos t ht) (Real.exp_pos _)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : KR_nonneg. -/
theorem KR_nonneg (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 ≤ KR t x0 := (KR_pos t ht x0).le

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : KL_nonneg. -/
theorem KL_nonneg (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 ≤ KL t x0 := (KL_pos t ht x0).le

/-- The chain rule for `s ↦ e^{−π(s+c)²t}`. -/
theorem hasDerivAt_gauss_shift (t c x : ℝ) :
    HasDerivAt (fun s => Real.exp (-(π * (s + c) ^ 2 * t)))
      (-(2 * π * t * (x + c)) * Real.exp (-(π * (x + c) ^ 2 * t))) x := by
  have h : HasDerivAt (fun s => -(π * (s + c) ^ 2 * t)) (-(2 * π * t * (x + c))) x := by
    have := ((((hasDerivAt_id x).add_const c).pow 2).const_mul π).mul_const t |>.neg
    convert this using 1; simp; ring
  convert h.exp using 1; ring

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : dgR. -/
theorem dgR (t x : ℝ) (n : ℕ) : HasDerivAt (fun s => gR t s n) (gRq t x n) x :=
  hasDerivAt_gauss_shift t n x

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : dgL. -/
theorem dgL (t x : ℝ) (n : ℕ) : HasDerivAt (fun s => gL t s n) (gLq t x n) x := by
  have h := hasDerivAt_gauss_shift t (-((n : ℝ) + 1)) x
  simp only [← sub_eq_add_neg] at h
  exact h

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gTheta_partial_derives. -/
theorem gTheta_partial_derives (t x : ℝ) (N : ℕ) :
    HasDerivAt (fun s => gTheta_partial t s N) (gTheta_deriv_partial t x N) x :=
  (deriv_sum (fun k s => gR t s k) (fun k s => gRq t s k) N x fun k => dgR t x k).add
    (deriv_sum (fun k s => gL t s k) (fun k s => gLq t s k) N x fun k => dgL t x k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_gR. -/
theorem cont_gR (t : ℝ) (k : ℕ) : Continuous fun s => gR t s k := by unfold gR; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_gL. -/
theorem cont_gL (t : ℝ) (k : ℕ) : Continuous fun s => gL t s k := by unfold gL; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_gRq. -/
theorem cont_gRq (t : ℝ) (k : ℕ) : Continuous fun s => gRq t s k := by
  unfold gRq gR; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_gLq. -/
theorem cont_gLq (t : ℝ) (k : ℕ) : Continuous fun s => gLq t s k := by
  unfold gLq gL; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : cont_gTheta_deriv_partial. -/
theorem cont_gTheta_deriv_partial (t : ℝ) (N : ℕ) :
    Continuous fun s => gTheta_deriv_partial t s N :=
  (cont_sum (fun k s => gRq t s k) N (cont_gRq t)).add
    (cont_sum (fun k s => gLq t s k) N (cont_gLq t))

/-- The split `e^{−π u² t} = (e^{−(πt/2) u²})²` and the bound
`2πt |u| e^{−πu²t} ≤ 2πt (√(πt/2))⁻¹ · e^{−(πt/2)u²}`. -/
theorem deriv_term_bound (t u : ℝ) (ht : 0 < t) :
    |-(2 * π * t * u) * Real.exp (-(π * u ^ 2 * t))| ≤
      2 * π * t * (Real.sqrt (π * t / 2))⁻¹ * Real.exp (-(π * t / 2 * u ^ 2)) := by
  have ha := half_pos t ht
  have h2 : 0 < 2 * π * t := by have := pi_pos; positivity
  have hE : Real.exp (-(π * u ^ 2 * t)) =
      Real.exp (-(π * t / 2 * u ^ 2)) * Real.exp (-(π * t / 2 * u ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [abs_mul, abs_neg, abs_mul, abs_of_pos h2, abs_of_pos (Real.exp_pos _), hE]
  have hb := abs_gauss_bound (π * t / 2) u ha
  calc 2 * π * t * |u| * (Real.exp (-(π * t / 2 * u ^ 2)) * Real.exp (-(π * t / 2 * u ^ 2)))
      = 2 * π * t * (|u| * Real.exp (-(π * t / 2 * u ^ 2))) *
          Real.exp (-(π * t / 2 * u ^ 2)) := by ring
    _ ≤ 2 * π * t * (Real.sqrt (π * t / 2))⁻¹ * Real.exp (-(π * t / 2 * u ^ 2)) := by
      gcongr

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gRq_ball. -/
theorem gRq_ball (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (k : ℕ) (hb : |y - x0| < 1) :
    |gRq t y k| ≤ KR t x0 * wt t ^ k := by
  have ha := half_pos t ht
  have h1 := deriv_term_bound t (y + k) ht
  have h2 := exp_sq_geom_R (π * t / 2) y k ha
  have h3 : Real.exp (π * t / 2 * (4⁻¹ - y)) ≤ Real.exp (π * t / 2 * (4⁻¹ - x0 + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hb).1]) ha.le)
  refine h1.trans ?_
  rw [KR, wt, mul_assoc _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (const_pos t ht).le
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.exp_pos _).le k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gLq_ball. -/
theorem gLq_ball (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (k : ℕ) (hb : |y - x0| < 1) :
    |gLq t y k| ≤ KL t x0 * wt t ^ k := by
  have ha := half_pos t ht
  have h1 := deriv_term_bound t (y - ((k : ℝ) + 1)) ht
  have h2 := exp_sq_geom_L (π * t / 2) y k ha
  have h3 : Real.exp (π * t / 2 * (y - 3 / 4)) ≤ Real.exp (π * t / 2 * (x0 + 1 / 4)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hb).2]) ha.le)
  refine h1.trans ?_
  rw [KL, wt, mul_assoc _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (const_pos t ht).le
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.exp_pos _).le k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gRq_self. -/
theorem gRq_self (t : ℝ) (ht : 0 < t) (x : ℝ) (k : ℕ) : |gRq t x k| ≤ KR t x * wt t ^ k :=
  gRq_ball t ht x x k (by simp)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gLq_self. -/
theorem gLq_self (t : ℝ) (ht : 0 < t) (x : ℝ) (k : ℕ) : |gLq t x k| ≤ KL t x * wt t ^ k :=
  gLq_ball t ht x x k (by simp)

theorem summable_gRq (t : ℝ) (ht : 0 < t) (x : ℝ) : Summable (gRq t x) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).mul_left
    (KR t x)) fun k => by rw [Real.norm_eq_abs]; exact gRq_self t ht x k

theorem summable_gLq (t : ℝ) (ht : 0 < t) (x : ℝ) : Summable (gLq t x) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).mul_left
    (KL t x)) fun k => by rw [Real.norm_eq_abs]; exact gLq_self t ht x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : GTheta1R.
(Rocq: the `proj1_sig` limit of `dom_series_cv`; here the `tsum`, see `GTheta1R_spec`.) -/
noncomputable def GTheta1R (t x : ℝ) : ℝ := ∑' k, gRq t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : GTheta1L. -/
noncomputable def GTheta1L (t x : ℝ) : ℝ := ∑' k, gLq t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv.v : GTheta1. -/
noncomputable def GTheta1 (t x : ℝ) : ℝ := GTheta1R t x + GTheta1L t x

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : GTheta1R_spec. -/
theorem GTheta1R_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), gRq t x k) atTop (𝓝 (GTheta1R t x)) :=
  ((summable_gRq t ht x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : GTheta1L_spec. -/
theorem GTheta1L_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), gLq t x k) atTop (𝓝 (GTheta1L t x)) :=
  ((summable_gLq t ht x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : GTheta1_spec. -/
theorem GTheta1_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (gTheta_deriv_partial t x) atTop (𝓝 (GTheta1 t x)) :=
  (GTheta1R_spec t ht x).add (GTheta1L_spec t ht x)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : Hr1. -/
theorem Hr1 : (0 : ℝ) < 1 := one_pos

/-- The uniform tail bound behind `gTheta_deriv_cvu`. -/
theorem gTheta_deriv_tail (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (n : ℕ) (hb : |y - x0| < 1) :
    |GTheta1 t y - gTheta_deriv_partial t y n| ≤
      (KR t x0 + KL t x0) * wt t ^ (n + 1) / (1 - wt t) := by
  have hR := geom_tail_est (gRq t y) _ (KR t x0) (wt t) (wt_nonneg t) (wt_lt1 t ht)
    (KR_nonneg t ht x0) (GTheta1R_spec t ht y) (fun k => gRq_ball t ht x0 y k hb) n
  have hL := geom_tail_est (gLq t y) _ (KL t x0) (wt t) (wt_nonneg t) (wt_lt1 t ht)
    (KL_nonneg t ht x0) (GTheta1L_spec t ht y) (fun k => gLq_ball t ht x0 y k hb) n
  have hsplit : GTheta1 t y - gTheta_deriv_partial t y n =
      (GTheta1R t y - ∑ k ∈ range (n + 1), gRq t y k) +
        (GTheta1L t y - ∑ k ∈ range (n + 1), gLq t y k) := by
    rw [GTheta1, gTheta_deriv_partial]; ring
  rw [hsplit, add_mul, add_div]
  exact (abs_add_le _ _).trans (add_le_add hR hL)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : gTheta_deriv_cvu.
Rocq's `CVU`: the derivative partial sums converge uniformly on the unit ball at `x₀`. -/
theorem gTheta_deriv_cvu (t : ℝ) (ht : 0 < t) (x0 : ℝ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n y, N ≤ n → |y - x0| < 1 →
      |GTheta1 t y - gTheta_deriv_partial t y n| < ε := by
  intro ε hε
  have hw1 : 0 < 1 - wt t := by linarith [wt_lt1 t ht]
  have hlim : Tendsto (fun n : ℕ => (KR t x0 + KL t x0) * wt t ^ (n + 1) / (1 - wt t)) atTop
      (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).comp
      (tendsto_add_atTop_nat 1)).const_mul (KR t x0 + KL t x0) |>.div_const (1 - wt t)
    simpa using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n y hn hb => (gTheta_deriv_tail t ht x0 y n hb).trans_lt (hN n hn)⟩

/-- `gTheta_deriv_cvu` as mathlib's `TendstoUniformlyOn` on `Metric.ball x₀ 1`. -/
theorem gTheta_deriv_tendstoUniformlyOn (t : ℝ) (ht : 0 < t) (x0 : ℝ) :
    TendstoUniformlyOn (fun N s => gTheta_deriv_partial t s N) (GTheta1 t) atTop
      (Metric.ball x0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := gTheta_deriv_cvu t ht x0 ε hε
  refine eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩
  rw [Real.dist_eq]
  exact hN n y hn (by rwa [Metric.mem_ball, Real.dist_eq] at hy)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : GTheta_C1.
`Θ_t` is differentiable with derivative `GTheta1 t x`. -/
theorem GTheta_C1 (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (GTheta t) (GTheta1 t x) x :=
  hasDerivAt_of_tendstoUniformlyOn (f := fun N s => gTheta_partial t s N) Metric.isOpen_ball
    (gTheta_deriv_tendstoUniformlyOn t ht x)
    (Eventually.of_forall fun N y _ => gTheta_partial_derives t y N)
    (fun y _ => GTheta_spec t y ht) (Metric.mem_ball_self one_pos)

/-- ORACLE: spectral-theory/GaussPeriodDeriv.v : GTheta_cont. -/
theorem GTheta_cont (t : ℝ) (ht : 0 < t) : Continuous (GTheta t) :=
  continuous_iff_continuousAt.2 fun x => (GTheta_C1 t ht x).continuousAt

/-- `deriv (GTheta t) = GTheta1 t`. -/
theorem deriv_GTheta (t : ℝ) (ht : 0 < t) : deriv (GTheta t) = GTheta1 t :=
  funext fun x => (GTheta_C1 t ht x).deriv

/-- The derivative is the termwise `ℤ`-sum: `Θ_t'(x) = ∑_{n∈ℤ} −2πt(x+n) e^{−π(x+n)²t}`. -/
theorem hasSum_GTheta1_int (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℤ => -(2 * π * t * (x + n)) * Real.exp (-(π * (x + n) ^ 2 * t)))
      (GTheta1 t x) := by
  change HasSum _ (GTheta1R t x + GTheta1L t x)
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · have e : (fun n : ℕ => -(2 * π * t * (x + ((n : ℤ) : ℝ))) *
        Real.exp (-(π * (x + ((n : ℤ) : ℝ)) ^ 2 * t))) = gRq t x := by
      funext n; simp [gRq, gR]
    rw [e]; exact (summable_gRq t ht x).hasSum
  · have e : (fun n : ℕ => -(2 * π * t * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ))) *
        Real.exp (-(π * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2 * t))) = gLq t x := by
      funext n; simp only [gLq, gL]; push_cast; ring_nf
    rw [e]; exact (summable_gLq t ht x).hasSum

end TDLean.Spectral.GaussPeriodDeriv
