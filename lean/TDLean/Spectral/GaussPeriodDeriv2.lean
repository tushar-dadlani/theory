/-
  TDLean.Spectral.GaussPeriodDeriv2

  ORACLE: spectral-theory/GaussPeriodDeriv2.v

  WHAT IS PROVED. The periodised Gaussian `Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}`
  (`GaussPeriodTotal.GTheta`, `t > 0`) is twice differentiable in `x`: its derivative
  `GaussPeriodDeriv.GTheta1` has derivative
    `Θ_t''(x) = ∑_{n∈ℤ} ((2πt(x+n))² − 2πt) e^{−π(x+n)²t}`   (`GTheta_C2`),
  so `Θ_t'` is continuous (`GTheta1_cont`). Same route as `GaussPeriodDeriv`: termwise
  derivatives (`dgRq`, `dgLq`, `gTheta_deriv_partial_derives`), pointwise convergence
  (`GTheta2*_spec`), uniform convergence on unit balls (`gTheta_deriv2_cvu`) from the
  per-term domination `|gRq2| ≤ KR2(x₀)·(e^{−πt/2})ᵏ` (`gRq2_ball`, `gLq2_ball`), built on the
  second-moment bounds `w e^{−w} ≤ 1` (`t_exp_neg_le1`), `u² e^{−au²} ≤ 1/a`
  (`abs_gauss_bound2`), `(1+u²) e^{−au²} ≤ 1 + 1/a` (`poly2_gauss_bound`).
  Part C: `ftil t u = Θ_t(u/2π)` with `ftil t 0 = θ(t)` (`ftil_at_0`), `2π`-periodic
  (`ftil_period_2PI`), continuous, with derivatives `ftil1`, `ftil2` (`ftil_C1`, `ftil_C2`,
  `ftil1_cont`). All 31 Rocq results and the 11 definitions ported.

  TRANSCRIPTION. As in `GaussPeriodDeriv`: `derivable_pt_lim` is `HasDerivAt`, `continuity`
  is `Continuous`, `Un_cv` is `Tendsto … atTop (𝓝 ·)`, `sum_f_R0 f N` is
  `∑ k ∈ range (N+1), f k`, `INR (S k)` is `(k : ℝ) + 1`; Rocq's `CVU` is stated literally in
  `gTheta_deriv2_cvu` and as `TendstoUniformlyOn` in `gTheta_deriv2_tendstoUniformlyOn`. The
  section variable `t` is explicit and `0 < t` is assumed only where used; Rocq's `Ht`
  arguments of `GTheta`, `ftil`, … disappear (`GTheta t` is a `tsum`). `GTheta2R/L` are `tsum`s,
  proved equal to the Rocq `proj1_sig` limits by `GTheta2R_spec`, `GTheta2L_spec`.

  MATHLIB IDENTIFICATIONS.
  * `GTheta_C2` is `hasDerivAt_of_tendstoUniformlyOn`; `deriv_GTheta1`:
    `deriv (GTheta1 t) = GTheta2 t`.
  * `hasSum_GTheta2_int`: `GTheta2 t x = ∑_{n∈ℤ} ((2πt(x+n))² − 2πt) e^{−π(x+n)²t}`.
  * `GTheta2_continuous` (uniform limit of continuous partial sums,
    `TendstoUniformlyOn.continuousOn`) and hence `contDiff_GTheta_two : ContDiff ℝ 2 (GTheta t)`
    — the "C²" of the Rocq header, which Rocq itself only proves as twice-differentiable plus
    continuity of the first derivative.
  * `ftil_C1`, `ftil_C2` are `HasDerivAt.comp` with `hasDerivAt_div_const`.

  FINDINGS. All true as stated; nothing vacuous. The Rocq file proves `Θ_t'` differentiable
  but not `Θ_t''` continuous, so its "globally-C²" for `ftil` is literally only "twice
  differentiable, `C¹`"; the genuine `C²` (`contDiff_GTheta_two`, `contDiff_ftil_two`) is added
  here. `0 < t` is unnecessary for `dgRq`, `dgLq`, `gTheta_deriv_partial_derives` and the
  continuity lemmas (any real `t`), and `ftil_period_2PI` holds for every `t`
  (`GTheta_add_one`). `KR2_nonneg`, `KL2_nonneg` hold strictly (`KR2_pos`). Rocq "no new
  axioms (classical Reals only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodDeriv

namespace TDLean.Spectral.GaussPeriodDeriv2

open Real Filter Topology Finset
open TDLean.Spectral.GaussPeriodization TDLean.Spectral.GaussPeriodTotal
  TDLean.Spectral.GaussPeriodDeriv TDLean.Spectral.JacobiTheta

/-! ## Part A'. Second-moment analytic helpers -/

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : t_exp_neg_le1. `w e^{−w} ≤ 1` for `w ≥ 0`. -/
theorem t_exp_neg_le1 (w : ℝ) (_hw : 0 ≤ w) : w * Real.exp (-w) ≤ 1 := by
  have h1 : w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  calc w * Real.exp (-w) ≤ Real.exp w * Real.exp (-w) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : abs_gauss_bound2. `u² e^{−au²} ≤ 1/a`. -/
theorem abs_gauss_bound2 (a u : ℝ) (ha : 0 < a) : u ^ 2 * Real.exp (-(a * u ^ 2)) ≤ a⁻¹ := by
  have h := t_exp_neg_le1 (a * u ^ 2) (by positivity)
  have e : u ^ 2 * Real.exp (-(a * u ^ 2)) = a⁻¹ * (a * u ^ 2 * Real.exp (-(a * u ^ 2))) := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (inv_nonneg.2 ha.le) h

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : poly2_gauss_bound.
`(1 + u²) e^{−au²} ≤ 1 + 1/a`. -/
theorem poly2_gauss_bound (a u : ℝ) (ha : 0 < a) :
    (1 + u ^ 2) * Real.exp (-(a * u ^ 2)) ≤ 1 + a⁻¹ := by
  have h1 : Real.exp (-(a * u ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
  have h2 := abs_gauss_bound2 a u ha
  rw [add_mul, one_mul]; exact add_le_add h1 h2

/-! ## Part B'. Second derivative of the periodization -/

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : gRq2. -/
noncomputable def gRq2 (t x : ℝ) (k : ℕ) : ℝ :=
  ((2 * π * t * (x + k)) ^ 2 - 2 * π * t) * gR t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : gLq2. -/
noncomputable def gLq2 (t x : ℝ) (k : ℕ) : ℝ :=
  ((2 * π * t * (x - ((k : ℝ) + 1))) ^ 2 - 2 * π * t) * gL t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : gTheta_deriv2_partial. -/
noncomputable def gTheta_deriv2_partial (t x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), gRq2 t x k + ∑ k ∈ range (N + 1), gLq2 t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : KR2. -/
noncomputable def KR2 (t x0 : ℝ) : ℝ :=
  ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) *
    Real.exp (π * t / 2 * (4⁻¹ - x0 + 1))

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : KL2. -/
noncomputable def KL2 (t x0 : ℝ) : ℝ :=
  ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) * Real.exp (π * t / 2 * (x0 + 1 / 4))

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : half_pos2. -/
theorem half_pos2 (t : ℝ) (ht : 0 < t) : 0 < π * t / 2 := half_pos t ht

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : dgRq. (Any real `t`.) -/
theorem dgRq (t x : ℝ) (k : ℕ) : HasDerivAt (fun s => gRq t s k) (gRq2 t x k) x := by
  have hp : HasDerivAt (fun s => -(2 * π * t * (s + k))) (-(2 * π * t)) x := by
    simpa using (((hasDerivAt_id x).add_const (k : ℝ)).const_mul (2 * π * t)).neg
  convert hp.mul (dgR t x k) using 1
  simp only [gRq2, gRq]; ring

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : dgLq. (Any real `t`.) -/
theorem dgLq (t x : ℝ) (k : ℕ) : HasDerivAt (fun s => gLq t s k) (gLq2 t x k) x := by
  have hp : HasDerivAt (fun s => -(2 * π * t * (s - ((k : ℝ) + 1)))) (-(2 * π * t)) x := by
    simpa using (((hasDerivAt_id x).sub_const ((k : ℝ) + 1)).const_mul (2 * π * t)).neg
  convert hp.mul (dgL t x k) using 1
  simp only [gLq2, gLq]; ring

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gTheta_deriv_partial_derives. -/
theorem gTheta_deriv_partial_derives (t x : ℝ) (N : ℕ) :
    HasDerivAt (fun s => gTheta_deriv_partial t s N) (gTheta_deriv2_partial t x N) x :=
  (deriv_sum (fun k s => gRq t s k) (fun k s => gRq2 t s k) N x fun k => dgRq t x k).add
    (deriv_sum (fun k s => gLq t s k) (fun k s => gLq2 t s k) N x fun k => dgLq t x k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : cont_gRq2. -/
theorem cont_gRq2 (t : ℝ) (k : ℕ) : Continuous fun s => gRq2 t s k := by
  unfold gRq2 gR; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : cont_gLq2. -/
theorem cont_gLq2 (t : ℝ) (k : ℕ) : Continuous fun s => gLq2 t s k := by
  unfold gLq2 gL; fun_prop

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : cont_gTheta_deriv2_partial. -/
theorem cont_gTheta_deriv2_partial (t : ℝ) (N : ℕ) :
    Continuous fun s => gTheta_deriv2_partial t s N :=
  (cont_sum (fun k s => gRq2 t s k) N (cont_gRq2 t)).add
    (cont_sum (fun k s => gLq2 t s k) N (cont_gLq2 t))

/-- The common per-term bound: with `a = πt/2`,
`|((2πtu)² − 2πt) e^{−πu²t}| ≤ ((2πt)² + 2πt)(1 + 1/a) e^{−au²}`. -/
theorem deriv2_term_bound (t u : ℝ) (ht : 0 < t) :
    |((2 * π * t * u) ^ 2 - 2 * π * t) * Real.exp (-(π * u ^ 2 * t))| ≤
      ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) *
        Real.exp (-(π * t / 2 * u ^ 2)) := by
  have ha := half_pos t ht
  have h2 : 0 < 2 * π * t := by have := pi_pos; positivity
  set E := Real.exp (-(π * t / 2 * u ^ 2)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE : Real.exp (-(π * u ^ 2 * t)) = E * E := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have hpoly : |(2 * π * t * u) ^ 2 - 2 * π * t| ≤ ((2 * π * t) ^ 2 + 2 * π * t) * (1 + u ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * π * t * u), sq_nonneg u,
      mul_nonneg (sq_nonneg (2 * π * t)) (sq_nonneg u), mul_nonneg h2.le (sq_nonneg u)]
  have hb := poly2_gauss_bound (π * t / 2) u ha
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
  have hK : 0 ≤ (2 * π * t) ^ 2 + 2 * π * t := by positivity
  rw [abs_mul, hE, abs_of_pos (mul_pos hE0 hE0)]
  calc |(2 * π * t * u) ^ 2 - 2 * π * t| * (E * E)
      ≤ ((2 * π * t) ^ 2 + 2 * π * t) * (1 + u ^ 2) * (E * E) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((2 * π * t) ^ 2 + 2 * π * t) * ((1 + u ^ 2) * E) * E := by ring
    _ ≤ ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) * E := by
        gcongr

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gRq2_ball. -/
theorem gRq2_ball (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (k : ℕ) (hb : |y - x0| < 1) :
    |gRq2 t y k| ≤ KR2 t x0 * wt t ^ k := by
  have ha := half_pos t ht
  have h1 := deriv2_term_bound t (y + k) ht
  have h2 := exp_sq_geom_R (π * t / 2) y k ha
  have h3 : Real.exp (π * t / 2 * (4⁻¹ - y)) ≤ Real.exp (π * t / 2 * (4⁻¹ - x0 + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hb).1]) ha.le)
  have hC : 0 ≤ ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) := by
    have := pi_pos; positivity
  refine (show |gRq2 t y k| = _ from rfl).trans_le (h1.trans ?_)
  rw [KR2, wt, mul_assoc _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.exp_pos _).le k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gLq2_ball. -/
theorem gLq2_ball (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (k : ℕ) (hb : |y - x0| < 1) :
    |gLq2 t y k| ≤ KL2 t x0 * wt t ^ k := by
  have ha := half_pos t ht
  have h1 := deriv2_term_bound t (y - ((k : ℝ) + 1)) ht
  have h2 := exp_sq_geom_L (π * t / 2) y k ha
  have h3 : Real.exp (π * t / 2 * (y - 3 / 4)) ≤ Real.exp (π * t / 2 * (x0 + 1 / 4)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hb).2]) ha.le)
  have hC : 0 ≤ ((2 * π * t) ^ 2 + 2 * π * t) * (1 + (π * t / 2)⁻¹) := by
    have := pi_pos; positivity
  refine (show |gLq2 t y k| = _ from rfl).trans_le (h1.trans ?_)
  rw [KL2, wt, mul_assoc _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.exp_pos _).le k)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gRq2_self. -/
theorem gRq2_self (t : ℝ) (ht : 0 < t) (x : ℝ) (k : ℕ) : |gRq2 t x k| ≤ KR2 t x * wt t ^ k :=
  gRq2_ball t ht x x k (by simp)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gLq2_self. -/
theorem gLq2_self (t : ℝ) (ht : 0 < t) (x : ℝ) (k : ℕ) : |gLq2 t x k| ≤ KL2 t x * wt t ^ k :=
  gLq2_ball t ht x x k (by simp)

/-- `KR2` is in fact positive. -/
theorem KR2_pos (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 < KR2 t x0 := by
  have := pi_pos; have := half_pos t ht; unfold KR2; positivity

/-- `KL2` is in fact positive. -/
theorem KL2_pos (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 < KL2 t x0 := by
  have := pi_pos; have := half_pos t ht; unfold KL2; positivity

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : KR2_nonneg. -/
theorem KR2_nonneg (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 ≤ KR2 t x0 := (KR2_pos t ht x0).le

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : KL2_nonneg. -/
theorem KL2_nonneg (t : ℝ) (ht : 0 < t) (x0 : ℝ) : 0 ≤ KL2 t x0 := (KL2_pos t ht x0).le

theorem summable_gRq2 (t : ℝ) (ht : 0 < t) (x : ℝ) : Summable (gRq2 t x) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).mul_left
    (KR2 t x)) fun k => by rw [Real.norm_eq_abs]; exact gRq2_self t ht x k

theorem summable_gLq2 (t : ℝ) (ht : 0 < t) (x : ℝ) : Summable (gLq2 t x) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).mul_left
    (KL2 t x)) fun k => by rw [Real.norm_eq_abs]; exact gLq2_self t ht x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : GTheta2R.
(Rocq: the `proj1_sig` limit of `dom_series_cv`; here the `tsum`, see `GTheta2R_spec`.) -/
noncomputable def GTheta2R (t x : ℝ) : ℝ := ∑' k, gRq2 t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : GTheta2L. -/
noncomputable def GTheta2L (t x : ℝ) : ℝ := ∑' k, gLq2 t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : GTheta2. -/
noncomputable def GTheta2 (t x : ℝ) : ℝ := GTheta2R t x + GTheta2L t x

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : GTheta2R_spec. -/
theorem GTheta2R_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), gRq2 t x k) atTop (𝓝 (GTheta2R t x)) :=
  ((summable_gRq2 t ht x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : GTheta2L_spec. -/
theorem GTheta2L_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), gLq2 t x k) atTop (𝓝 (GTheta2L t x)) :=
  ((summable_gLq2 t ht x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : GTheta2_spec. -/
theorem GTheta2_spec (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Tendsto (gTheta_deriv2_partial t x) atTop (𝓝 (GTheta2 t x)) :=
  (GTheta2R_spec t ht x).add (GTheta2L_spec t ht x)

/-- The uniform tail bound behind `gTheta_deriv2_cvu`. -/
theorem gTheta_deriv2_tail (t : ℝ) (ht : 0 < t) (x0 y : ℝ) (n : ℕ) (hb : |y - x0| < 1) :
    |GTheta2 t y - gTheta_deriv2_partial t y n| ≤
      (KR2 t x0 + KL2 t x0) * wt t ^ (n + 1) / (1 - wt t) := by
  have hR := geom_tail_est (gRq2 t y) _ (KR2 t x0) (wt t) (wt_nonneg t) (wt_lt1 t ht)
    (KR2_nonneg t ht x0) (GTheta2R_spec t ht y) (fun k => gRq2_ball t ht x0 y k hb) n
  have hL := geom_tail_est (gLq2 t y) _ (KL2 t x0) (wt t) (wt_nonneg t) (wt_lt1 t ht)
    (KL2_nonneg t ht x0) (GTheta2L_spec t ht y) (fun k => gLq2_ball t ht x0 y k hb) n
  have hsplit : GTheta2 t y - gTheta_deriv2_partial t y n =
      (GTheta2R t y - ∑ k ∈ range (n + 1), gRq2 t y k) +
        (GTheta2L t y - ∑ k ∈ range (n + 1), gLq2 t y k) := by
    rw [GTheta2, gTheta_deriv2_partial]; ring
  rw [hsplit, add_mul, add_div]
  exact (abs_add_le _ _).trans (add_le_add hR hL)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : gTheta_deriv2_cvu.
Rocq's `CVU`: the second-derivative partial sums converge uniformly on the unit ball at
`x₀`. -/
theorem gTheta_deriv2_cvu (t : ℝ) (ht : 0 < t) (x0 : ℝ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n y, N ≤ n → |y - x0| < 1 →
      |GTheta2 t y - gTheta_deriv2_partial t y n| < ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (KR2 t x0 + KL2 t x0) * wt t ^ (n + 1) / (1 - wt t))
      atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (wt_nonneg t) (wt_lt1 t ht)).comp
      (tendsto_add_atTop_nat 1)).const_mul (KR2 t x0 + KL2 t x0) |>.div_const (1 - wt t)
    simpa using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n y hn hb => (gTheta_deriv2_tail t ht x0 y n hb).trans_lt (hN n hn)⟩

/-- `gTheta_deriv2_cvu` as mathlib's `TendstoUniformlyOn` on `Metric.ball x₀ 1`. -/
theorem gTheta_deriv2_tendstoUniformlyOn (t : ℝ) (ht : 0 < t) (x0 : ℝ) :
    TendstoUniformlyOn (fun N s => gTheta_deriv2_partial t s N) (GTheta2 t) atTop
      (Metric.ball x0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := gTheta_deriv2_cvu t ht x0 ε hε
  refine eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩
  rw [Real.dist_eq]
  exact hN n y hn (by rwa [Metric.mem_ball, Real.dist_eq] at hy)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : GTheta_C2.
`Θ_t'` is differentiable with derivative `GTheta2 t x`. -/
theorem GTheta_C2 (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (GTheta1 t) (GTheta2 t x) x :=
  hasDerivAt_of_tendstoUniformlyOn (f := fun N s => gTheta_deriv_partial t s N)
    Metric.isOpen_ball (gTheta_deriv2_tendstoUniformlyOn t ht x)
    (Eventually.of_forall fun N y _ => gTheta_deriv_partial_derives t y N)
    (fun y _ => GTheta1_spec t ht y) (Metric.mem_ball_self one_pos)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : GTheta1_cont. -/
theorem GTheta1_cont (t : ℝ) (ht : 0 < t) : Continuous (GTheta1 t) :=
  continuous_iff_continuousAt.2 fun x => (GTheta_C2 t ht x).continuousAt

/-- `deriv (GTheta1 t) = GTheta2 t`. -/
theorem deriv_GTheta1 (t : ℝ) (ht : 0 < t) : deriv (GTheta1 t) = GTheta2 t :=
  funext fun x => (GTheta_C2 t ht x).deriv

/-- `Θ_t''` is continuous: a locally uniform limit of continuous partial sums. (Not in Rocq.) -/
theorem GTheta2_continuous (t : ℝ) (ht : 0 < t) : Continuous (GTheta2 t) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := (gTheta_deriv2_tendstoUniformlyOn t ht x).continuousOn
    (Frequently.of_forall fun N => (cont_gTheta_deriv2_partial t N).continuousOn)
  exact h.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- **`Θ_t` is `C²`** (`ContDiff ℝ 2`). -/
theorem contDiff_GTheta_two (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (GTheta t) := by
  have h1 : ContDiff ℝ 1 (GTheta1 t) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (GTheta_C2 t ht x).differentiableAt,
      by rw [deriv_GTheta1 t ht]; exact GTheta2_continuous t ht⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (GTheta_C1 t ht x).differentiableAt, by simp, ?_⟩
  rw [deriv_GTheta t ht]; exact h1

/-- The second derivative is the termwise `ℤ`-sum:
`Θ_t''(x) = ∑_{n∈ℤ} ((2πt(x+n))² − 2πt) e^{−π(x+n)²t}`. -/
theorem hasSum_GTheta2_int (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℤ => ((2 * π * t * (x + n)) ^ 2 - 2 * π * t) *
      Real.exp (-(π * (x + n) ^ 2 * t))) (GTheta2 t x) := by
  change HasSum _ (GTheta2R t x + GTheta2L t x)
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · have e : (fun n : ℕ => ((2 * π * t * (x + ((n : ℤ) : ℝ))) ^ 2 - 2 * π * t) *
        Real.exp (-(π * (x + ((n : ℤ) : ℝ)) ^ 2 * t))) = gRq2 t x := by
      funext n; simp [gRq2, gR]
    rw [e]; exact (summable_gRq2 t ht x).hasSum
  · have e : (fun n : ℕ => ((2 * π * t * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ))) ^ 2 - 2 * π * t) *
        Real.exp (-(π * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2 * t))) = gLq2 t x := by
      funext n; simp only [gLq2, gL]; push_cast; ring_nf
    rw [e]; exact (summable_gLq2 t ht x).hasSum

/-! ## Part C. The `2π`-rescaled representative `ftil` -/

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : ftil. `Θ_t(u/2π)`. -/
noncomputable def ftil (t u : ℝ) : ℝ := GTheta t (u / (2 * π))

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : ftil1. -/
noncomputable def ftil1 (t u : ℝ) : ℝ := (2 * π)⁻¹ * GTheta1 t (u / (2 * π))

/-- ORACLE (definition): spectral-theory/GaussPeriodDeriv2.v : ftil2. -/
noncomputable def ftil2 (t u : ℝ) : ℝ := (2 * π)⁻¹ * ((2 * π)⁻¹ * GTheta2 t (u / (2 * π)))

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : twoPI_pos. -/
theorem twoPI_pos : 0 < 2 * π := by have := pi_pos; positivity

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : twoPI_ne. -/
theorem twoPI_ne : 2 * π ≠ 0 := twoPI_pos.ne'

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : dcov. (`hasDerivAt_div_const`.) -/
theorem dcov (u : ℝ) : HasDerivAt (fun v => v / (2 * π)) (2 * π)⁻¹ u := by
  simpa [one_div] using (hasDerivAt_id u).div_const (2 * π)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil_at_0. `ftil t 0 = θ(t)`. -/
theorem ftil_at_0 (t : ℝ) (ht : 0 < t) : ftil t 0 = theta t := by
  rw [ftil, zero_div]; exact GTheta_at_0 t ht

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil_period_2PI. (Any real `t`.) -/
theorem ftil_period_2PI (t u : ℝ) : ftil t (u + 2 * π) = ftil t u := by
  rw [ftil, ftil, add_div, div_self twoPI_ne]; exact GTheta_add_one t _

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil_cont. -/
theorem ftil_cont (t : ℝ) (ht : 0 < t) : Continuous (ftil t) :=
  (GTheta_cont t ht).comp (continuous_id.div_const _)

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil_C1. -/
theorem ftil_C1 (t : ℝ) (ht : 0 < t) (u : ℝ) : HasDerivAt (ftil t) (ftil1 t u) u := by
  have h := (GTheta_C1 t ht (u / (2 * π))).comp u (dcov u)
  rw [ftil1, mul_comm]; exact h

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil_C2. -/
theorem ftil_C2 (t : ℝ) (ht : 0 < t) (u : ℝ) : HasDerivAt (ftil1 t) (ftil2 t u) u := by
  have h := ((GTheta_C2 t ht (u / (2 * π))).comp u (dcov u)).const_mul (2 * π)⁻¹
  rw [ftil2, mul_comm ((2 * π)⁻¹) (GTheta2 t _)]; exact h

/-- ORACLE: spectral-theory/GaussPeriodDeriv2.v : ftil1_cont. -/
theorem ftil1_cont (t : ℝ) (ht : 0 < t) : Continuous (ftil1 t) :=
  continuous_const.mul ((GTheta1_cont t ht).comp (continuous_id.div_const _))

/-- **`ftil t` is `C²`** (not in Rocq, whose "globally-C²" stops at `ftil1_cont`). -/
theorem contDiff_ftil_two (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (ftil t) :=
  (contDiff_GTheta_two t ht).comp (contDiff_id.div_const _)

end TDLean.Spectral.GaussPeriodDeriv2
