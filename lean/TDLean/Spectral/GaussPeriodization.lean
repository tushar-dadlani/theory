/-
  TDLean.Spectral.GaussPeriodization

  ORACLE: spectral-theory/GaussPeriodization.v

  WHAT IS PROVED. The periodised Gaussian (the lattice side of Poisson summation for
  `e^{−πy²t}`), split into the one-sided kernels `gR t x n = e^{−π(x+n)²t}` and
  `gL t x n = e^{−π(x−(n+1))²t}` with partial sums `gRp`, `gLp`,
  `gTheta_partial = gRp + gLp`:
  * `gR_le`, `gL_le`: termwise domination by `q^n`, `q = e^{−πt}`, on `x ∈ [0,1]`; hence the
    partial sums are bounded by `(1 − q)⁻¹` (`gRp_bound`, `gLp_bound`), increasing
    (`gRp_growing`, `gLp_growing`), and `gTheta_partial t x` converges
    (`gauss_period_converges`, proved in the strong form `tendsto_gTheta_partial`: the limit
    is `gauss_theta t x := ∑' gR + ∑' gL`);
  * at the lattice point `x = 0` the periodisation is `θ` (`gauss_period_at_0`).

  IDENTIFICATIONS WITH MATHLIB. `sum_f_R0 f N = ∑ i ∈ range (N+1), f i`, `Un_cv` is
  `Tendsto … atTop (𝓝 ·)`, `Un_growing` is `Monotone`. Rocq's `gauss_theta` (a
  `proj1_sig` of a `sig` taking proofs of `0 < t`, `0 ≤ x ≤ 1`) becomes the proof-free
  `gauss_theta t x := ∑' n, gR t x n + ∑' n, gL t x n`. Added graph edges:
  * `gauss_theta_eq_tsum_int`: `gauss_theta t x = ∑_{n∈ℤ} e^{−π(x+n)²t}` (via
    `HasSum.of_nat_of_neg_add_one`), i.e. it is the classical `ℤ`-periodisation;
  * `summable_int_all`, `gaussPer_add_one`: that `ℤ`-sum converges for EVERY real `x` and is
    `1`-periodic in `x`; `gaussPer_zero`: at `x = 0` it is `JacobiTheta.theta t`.

  FINDINGS. All 16 Rocq results are true and ported with the same statements. The
  restriction `x ∈ [0,1]` is a device of the domination proof, not a limitation of the
  object: `summable_int_all` proves the periodisation converges for all `x` (by shifting to
  `[0,1)`). `gL_le` does not use `0 ≤ x` (only `x ≤ 1`), and `gR_le` uses only `0 ≤ x`.
  Axioms: L1.
-/
import TDLean.Spectral.JacobiTheta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace TDLean.Spectral.GaussPeriodization

open Real Filter Topology Finset
open TDLean.Spectral.JacobiTheta

/-- ORACLE: spectral-theory/GaussPeriodization.v : sqr_ge_self. `n ≤ n²` on `ℕ`. -/
theorem sqr_ge_self (n : ℕ) : (n : ℝ) ≤ (n : ℝ) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gR. `e^{−π(x+n)²t}`. -/
noncomputable def gR (t x : ℝ) (n : ℕ) : ℝ := Real.exp (-(π * (x + n) ^ 2 * t))

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gL. `e^{−π(x−(n+1))²t}`. -/
noncomputable def gL (t x : ℝ) (n : ℕ) : ℝ := Real.exp (-(π * (x - ((n : ℝ) + 1)) ^ 2 * t))

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gRp. -/
noncomputable def gRp (t x : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), gR t x i

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gLp. -/
noncomputable def gLp (t x : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), gL t x i

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gTheta_partial. -/
noncomputable def gTheta_partial (t x : ℝ) (N : ℕ) : ℝ := gRp t x N + gLp t x N

/-! ### Termwise geometric domination -/

private theorem exp_le_geom (t y : ℝ) (n : ℕ) (ht : 0 < t) (hy : (n : ℝ) ≤ y ^ 2) :
    Real.exp (-(π * y ^ 2 * t)) ≤ Real.exp (-(π * t)) ^ n := by
  rw [exp_INR_pow]
  apply Real.exp_le_exp.mpr
  have : π * t * n ≤ π * t * y ^ 2 :=
    mul_le_mul_of_nonneg_left hy (mul_pos Real.pi_pos ht).le
  nlinarith

/-- ORACLE: spectral-theory/GaussPeriodization.v : gR_le. -/
theorem gR_le (t x : ℝ) (n : ℕ) (ht : 0 < t) (hx0 : 0 ≤ x) :
    gR t x n ≤ Real.exp (-(π * t)) ^ n := by
  refine exp_le_geom t _ n ht ?_
  have := sqr_ge_self n
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- ORACLE: spectral-theory/GaussPeriodization.v : gL_le. (`0 ≤ x` is not used.) -/
theorem gL_le (t x : ℝ) (n : ℕ) (ht : 0 < t) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gL t x n ≤ Real.exp (-(π * t)) ^ n := by
  refine exp_le_geom t _ n ht ?_
  have := sqr_ge_self n
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- ORACLE: spectral-theory/GaussPeriodization.v : gRp_bound. -/
theorem gRp_bound (t x : ℝ) (N : ℕ) (ht : 0 < t) (hx0 : 0 ≤ x) :
    gRp t x N ≤ (1 - Real.exp (-(π * t)))⁻¹ :=
  (sum_f_R0_le _ _ N fun i => gR_le t x i ht hx0).trans
    (geom_partial_bound _ N (Real.exp_pos _).le (theta_ratio_lt1 t ht))

/-- ORACLE: spectral-theory/GaussPeriodization.v : gLp_bound. -/
theorem gLp_bound (t x : ℝ) (N : ℕ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gLp t x N ≤ (1 - Real.exp (-(π * t)))⁻¹ :=
  (sum_f_R0_le _ _ N fun i => gL_le t x i ht hx0 hx1).trans
    (geom_partial_bound _ N (Real.exp_pos _).le (theta_ratio_lt1 t ht))

/-- ORACLE: spectral-theory/GaussPeriodization.v : gRp_growing. -/
theorem gRp_growing (t x : ℝ) : Monotone (gRp t x) := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [gRp]
  rw [Finset.sum_range_succ _ (N + 1)]
  linarith [show 0 < gR t x (N + 1) from Real.exp_pos _]

/-- ORACLE: spectral-theory/GaussPeriodization.v : gLp_growing. -/
theorem gLp_growing (t x : ℝ) : Monotone (gLp t x) := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [gLp]
  rw [Finset.sum_range_succ _ (N + 1)]
  linarith [show 0 < gL t x (N + 1) from Real.exp_pos _]

/-! ### Convergence on `[0,1]` -/

theorem summable_gR (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) : Summable (gR t x) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => gR_le t x n ht hx0)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (theta_ratio_lt1 t ht))

theorem summable_gL (t x : ℝ) (ht : 0 < t) (hx1 : x ≤ 1) : Summable (gL t x) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (theta_ratio_lt1 t ht))
  refine exp_le_geom t _ n ht ?_
  have := sqr_ge_self n
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- ORACLE (definition): spectral-theory/GaussPeriodization.v : gauss_theta.
The periodised Gaussian `∑_{n≥0} gR + ∑_{n≥0} gL` (Rocq: the `proj1_sig` limit; here a
proof-free `tsum`, equal to that limit for `t > 0`, `x ∈ [0,1]` by
`tendsto_gTheta_partial`). -/
noncomputable def gauss_theta (t x : ℝ) : ℝ := ∑' n, gR t x n + ∑' n, gL t x n

/-- The strong form of `gauss_period_converges`: the limit is `gauss_theta t x`. -/
theorem tendsto_gTheta_partial (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (gTheta_partial t x) atTop (𝓝 (gauss_theta t x)) := by
  have hR := ((summable_gR t x ht hx0).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hL := ((summable_gL t x ht hx1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact hR.add hL

/-- ORACLE: spectral-theory/GaussPeriodization.v : gauss_period_converges.
For `t > 0`, `x ∈ [0,1]`, the periodised partial sums converge. -/
theorem gauss_period_converges (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ L, Tendsto (gTheta_partial t x) atTop (𝓝 L) :=
  ⟨_, tendsto_gTheta_partial t x ht hx0 hx1⟩

/-! ### At the lattice `x = 0` the periodisation is `θ` -/

/-- ORACLE: spectral-theory/GaussPeriodization.v : gL0. -/
theorem gL0 (t : ℝ) (n : ℕ) : gL t 0 n = theta_term t n := by
  simp only [gL, theta_term]; congr 1; ring

/-- ORACLE: spectral-theory/GaussPeriodization.v : gR0_0. -/
theorem gR0_0 (t : ℝ) : gR t 0 0 = 1 := by simp [gR]

/-- ORACLE: spectral-theory/GaussPeriodization.v : gR0_S. -/
theorem gR0_S (t : ℝ) (n : ℕ) : gR t 0 (n + 1) = theta_term t n := by
  simp only [gR, theta_term]; push_cast; ring_nf

/-- ORACLE: spectral-theory/GaussPeriodization.v : gLp0. -/
theorem gLp0 (t : ℝ) (N : ℕ) : gLp t 0 N = theta_partial t N := by
  simp only [gLp, theta_partial, gL0]

/-- ORACLE: spectral-theory/GaussPeriodization.v : gRp0_S. -/
theorem gRp0_S (t : ℝ) (N : ℕ) : gRp t 0 (N + 1) = 1 + theta_partial t N := by
  simp only [gRp, theta_partial]
  rw [Finset.sum_range_succ', gR0_0]
  simp only [gR0_S]
  ring

/-- ORACLE: spectral-theory/GaussPeriodization.v : gLp0_cv. -/
theorem gLp0_cv (t : ℝ) (ht : 0 < t) :
    Tendsto (gLp t 0) atTop (𝓝 (∑' n, theta_term t n)) := by
  simpa only [funext (gLp0 t)] using tendsto_theta_partial t ht

/-- ORACLE: spectral-theory/GaussPeriodization.v : gRp0_cv. -/
theorem gRp0_cv (t : ℝ) (ht : 0 < t) :
    Tendsto (gRp t 0) atTop (𝓝 (1 + ∑' n, theta_term t n)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [gRp0_S]
  exact (tendsto_theta_partial t ht).const_add 1

/-- ORACLE: spectral-theory/GaussPeriodization.v : gauss_period_at_0.
`Θ_t(0) = θ(t)`: the periodised partial sums at `x = 0` converge to `JacobiTheta.theta t`. -/
theorem gauss_period_at_0 (t : ℝ) (ht : 0 < t) :
    Tendsto (gTheta_partial t 0) atTop (𝓝 (theta t)) := by
  have h := (gRp0_cv t ht).add (gLp0_cv t ht)
  have he : 1 + ∑' n, theta_term t n + ∑' n, theta_term t n = theta t := by
    rw [theta]; ring
  rw [he] at h
  exact h

/-! ### Identification with the `ℤ`-indexed periodisation (added) -/

/-- The classical periodised Gaussian `Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}`. -/
noncomputable def gaussPer (t x : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-(π * (x + n) ^ 2 * t))

private theorem gL_eq_neg (t x : ℝ) (n : ℕ) :
    Real.exp (-(π * (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2 * t)) = gL t x n := by
  simp only [gL]; push_cast; ring_nf

theorem hasSum_int (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun n : ℤ => Real.exp (-(π * (x + n) ^ 2 * t))) (gauss_theta t x) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa [gR] using (summable_gR t x ht hx0).hasSum
  · simpa only [gL_eq_neg] using (summable_gL t x ht hx1).hasSum

/-- `gauss_theta` is the `ℤ`-periodisation of the Gaussian on `[0,1]`. -/
theorem gauss_theta_eq_tsum_int (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gauss_theta t x = gaussPer t x :=
  (hasSum_int t x ht hx0 hx1).tsum_eq.symm

/-- The `ℤ`-periodisation converges for every real `x` (not only `x ∈ [0,1]`). -/
theorem summable_int_all (t x : ℝ) (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-(π * (x + n) ^ 2 * t))) := by
  set m := ⌊x⌋
  set y := x - m
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
  have hy1 : y ≤ 1 := by have := Int.lt_floor_add_one x; simp only [y]; linarith
  have hs := (hasSum_int t y ht hy0 hy1).summable
  have := (Equiv.addLeft m).summable_iff.mpr hs
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, Equiv.coe_addLeft, y]
  push_cast; ring_nf

/-- `Θ_t` is `1`-periodic in `x`. -/
theorem gaussPer_add_one (t x : ℝ) : gaussPer t (x + 1) = gaussPer t x := by
  simp only [gaussPer]
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  congr 1; funext n
  simp only [Equiv.coe_addRight]; push_cast; ring_nf

/-- At `x = 0` the `ℤ`-periodisation is `JacobiTheta.theta`. -/
theorem gaussPer_zero (t : ℝ) (ht : 0 < t) : gaussPer t 0 = theta t := by
  rw [← gauss_theta_eq_tsum_int t 0 ht le_rfl zero_le_one]
  exact tendsto_nhds_unique (tendsto_gTheta_partial t 0 ht le_rfl zero_le_one)
    (gauss_period_at_0 t ht)

end TDLean.Spectral.GaussPeriodization
