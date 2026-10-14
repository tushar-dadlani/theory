/-
  TDLean.Spectral.GaussPeriodTotal

  ORACLE: spectral-theory/GaussPeriodTotal.v

  WHAT IS PROVED. The periodised Gaussian `Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}` as a total
  function of `x ∈ ℝ` (for `t > 0`), through the partial sums `gTheta_partial` of
  `GaussPeriodization`:
  * `q_pos`, `q_abs_lt1`: the ratio `q = e^{−πt}` lies in `(0, 1)`;
  * `gR_geom`, `gL_geom`: the perfect-square domination, for every real `x`,
    `gR t x n ≤ e^{πt(1/4−x)} qⁿ`, `gL t x n ≤ e^{πt(x−3/4)} qⁿ`;
  * `gRp_bound_all`, `gLp_bound_all`: the one-sided partial sums are bounded;
  * `gauss_conv_all`: the partial sums converge for every `x`; `GTheta`, `GTheta_spec`;
  * `GTheta_at_0`: `Θ_t(0) = θ(t)` (`JacobiTheta.theta`);
  * `gR_edge_cv0`, `gL_edge_cv0`, `gTheta_shift_cv`: the boundary terms vanish and the
    limit is shift invariant; `GTheta_periodic`, `GTheta_periodic_rev`: `Θ_t(x ± 1) = Θ_t(x)`.
  All 14 results ported (and the definition `GTheta`).

  MATHLIB IDENTIFICATIONS. `Un_cv` is `Tendsto … atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`).
  Rocq's `GTheta t Ht x` is `proj1_sig` of a convergence proof; here `GTheta t x` is
  `GaussPeriodization.gaussPer t x = ∑' n : ℤ, e^{−π(x+n)²t}` (the `ℤ`-indexed `tsum`), and
  `GTheta_spec` says the Rocq partial sums tend to it for every `x`
  (`hasSum_int_all : HasSum (n ↦ e^{−π(x+n)²t}) (∑' gR + ∑' gL)`). Periodicity is then also
  `GaussPeriodization.gaussPer_add_one`.

  FINDINGS. All true and correctly stated. The Rocq section hypothesis `t > 0` is carried
  only where it is used: `q_pos` needs nothing, `gR_geom`, `gL_geom` need only `0 ≤ t`, and
  periodicity holds for every `t` (`GTheta_add_one`). Axioms: L1.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.GaussPeriodization
import TDLean.Spectral.GaussPeriodicity

namespace TDLean.Spectral.GaussPeriodTotal

open Real Filter Topology Finset
open TDLean.Spectral.JacobiTheta TDLean.Spectral.GaussPeriodization
  TDLean.Spectral.GaussPeriodicity

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : q_pos. -/
theorem q_pos (t : ℝ) : 0 < Real.exp (-(π * t)) := Real.exp_pos _

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : q_abs_lt1. -/
theorem q_abs_lt1 (t : ℝ) (ht : 0 < t) : |Real.exp (-(π * t))| < 1 := by
  rw [abs_of_pos (q_pos t)]; exact theta_ratio_lt1 t ht

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gR_geom.
`gR t x n ≤ e^{πt(1/4 − x)} · (e^{−πt})ⁿ` for every real `x` (`t ≥ 0`). -/
theorem gR_geom (t x : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    gR t x n ≤ Real.exp (π * t * (4⁻¹ - x)) * Real.exp (-(π * t)) ^ n := by
  rw [gR, exp_INR_pow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpt : 0 ≤ π * t := mul_nonneg Real.pi_pos.le ht
  have := mul_nonneg hpt (sq_nonneg (x + n - 2⁻¹))
  nlinarith

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gL_geom.
`gL t x n ≤ e^{πt(x − 3/4)} · (e^{−πt})ⁿ` for every real `x` (`t ≥ 0`). -/
theorem gL_geom (t x : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    gL t x n ≤ Real.exp (π * t * (x - 3 / 4)) * Real.exp (-(π * t)) ^ n := by
  rw [gL, exp_INR_pow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpt : 0 ≤ π * t := mul_nonneg Real.pi_pos.le ht
  have := mul_nonneg hpt (sq_nonneg (x - n - 2⁻¹))
  nlinarith

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gRp_bound_all. -/
theorem gRp_bound_all (t x : ℝ) (N : ℕ) (ht : 0 < t) :
    gRp t x N ≤ Real.exp (π * t * (4⁻¹ - x)) * (1 - Real.exp (-(π * t)))⁻¹ := by
  refine (sum_f_R0_le _ _ N fun i => gR_geom t x i ht.le).trans ?_
  rw [sum_f_R0_scal]
  exact mul_le_mul_of_nonneg_left
    (geom_partial_bound _ N (q_pos t).le (theta_ratio_lt1 t ht)) (Real.exp_pos _).le

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gLp_bound_all. -/
theorem gLp_bound_all (t x : ℝ) (N : ℕ) (ht : 0 < t) :
    gLp t x N ≤ Real.exp (π * t * (x - 3 / 4)) * (1 - Real.exp (-(π * t)))⁻¹ := by
  refine (sum_f_R0_le _ _ N fun i => gL_geom t x i ht.le).trans ?_
  rw [sum_f_R0_scal]
  exact mul_le_mul_of_nonneg_left
    (geom_partial_bound _ N (q_pos t).le (theta_ratio_lt1 t ht)) (Real.exp_pos _).le

theorem summable_gR_all (t x : ℝ) (ht : 0 < t) : Summable (gR t x) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => gR_geom t x n ht.le)
    ((summable_geometric_of_lt_one (q_pos t).le (theta_ratio_lt1 t ht)).mul_left _)

theorem summable_gL_all (t x : ℝ) (ht : 0 < t) : Summable (gL t x) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => gL_geom t x n ht.le)
    ((summable_geometric_of_lt_one (q_pos t).le (theta_ratio_lt1 t ht)).mul_left _)

private theorem gL_eq_neg (t x : ℝ) (n : ℕ) :
    Real.exp (-(π * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2 * t)) = gL t x n := by
  simp only [gL]; push_cast; ring_nf

/-- The two one-sided sums together are the `ℤ`-indexed sum, for every real `x`. -/
theorem hasSum_int_all (t x : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-(π * (x + n) ^ 2 * t))) (∑' n, gR t x n + ∑' n, gL t x n) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa [gR] using (summable_gR_all t x ht).hasSum
  · simpa only [gL_eq_neg] using (summable_gL_all t x ht).hasSum

/-- ORACLE (definition): spectral-theory/GaussPeriodTotal.v : GTheta.
`Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}` (`GaussPeriodization.gaussPer`; Rocq: the `proj1_sig`
limit of `gauss_conv_all`, equal to this for `t > 0` by `GTheta_spec`). -/
noncomputable def GTheta (t x : ℝ) : ℝ := gaussPer t x

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : GTheta_spec.
The Rocq partial sums tend to `Θ_t(x)` for every real `x`. -/
theorem GTheta_spec (t x : ℝ) (ht : 0 < t) :
    Tendsto (gTheta_partial t x) atTop (𝓝 (GTheta t x)) := by
  rw [GTheta, gaussPer, (hasSum_int_all t x ht).tsum_eq]
  have hR := ((summable_gR_all t x ht).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hL := ((summable_gL_all t x ht).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact hR.add hL

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gauss_conv_all.
For every real `x` the partial sums converge. -/
theorem gauss_conv_all (t x : ℝ) (ht : 0 < t) :
    ∃ L, Tendsto (gTheta_partial t x) atTop (𝓝 L) :=
  ⟨_, GTheta_spec t x ht⟩

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : GTheta_at_0. `Θ_t(0) = θ(t)`. -/
theorem GTheta_at_0 (t : ℝ) (ht : 0 < t) : GTheta t 0 = theta t :=
  tendsto_nhds_unique (GTheta_spec t 0 ht) (gauss_period_at_0 t ht)

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gR_edge_cv0. -/
theorem gR_edge_cv0 (t x : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => gR t x (N + 1)) atTop (𝓝 0) :=
  gR_cv0_all t x ht

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gL_edge_cv0. -/
theorem gL_edge_cv0 (t x : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => gL t x N) atTop (𝓝 0) :=
  gL_cv0_all t x ht

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : gTheta_shift_cv. -/
theorem gTheta_shift_cv (t x L : ℝ) (ht : 0 < t)
    (hL : Tendsto (gTheta_partial t x) atTop (𝓝 L)) :
    Tendsto (gTheta_partial t (x + 1)) atTop (𝓝 L) :=
  gauss_period_shift_all t x L ht hL

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : GTheta_periodic. `Θ_t(x + 1) = Θ_t(x)`.
(Holds for every `t`, see `GaussPeriodization.gaussPer_add_one`; here through the Rocq
route.) -/
theorem GTheta_periodic (t x : ℝ) (ht : 0 < t) : GTheta t (x + 1) = GTheta t x :=
  tendsto_nhds_unique (GTheta_spec t (x + 1) ht) (gTheta_shift_cv t x _ ht (GTheta_spec t x ht))

/-- `GTheta_periodic` with no hypothesis on `t`. -/
theorem GTheta_add_one (t x : ℝ) : GTheta t (x + 1) = GTheta t x := gaussPer_add_one t x

/-- ORACLE: spectral-theory/GaussPeriodTotal.v : GTheta_periodic_rev. `Θ_t(x − 1) = Θ_t(x)`. -/
theorem GTheta_periodic_rev (t x : ℝ) (ht : 0 < t) : GTheta t (x - 1) = GTheta t x := by
  have h := GTheta_periodic t (x - 1) ht
  rw [sub_add_cancel] at h
  exact h.symm

end TDLean.Spectral.GaussPeriodTotal
