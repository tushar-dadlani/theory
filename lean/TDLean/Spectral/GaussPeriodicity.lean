/-
  TDLean.Spectral.GaussPeriodicity

  ORACLE: spectral-theory/GaussPeriodicity.v

  WHAT IS PROVED. The periodised Gaussian `Θ_t(x) = ∑_{n∈ℤ} e^{−π(x+n)²t}` (partial sums
  `gTheta_partial` of `GaussPeriodization`) is `1`-periodic, by boundary-term telescoping:
  * `gRp_S`, `gLp_S`: one-step unfoldings of the one-sided partial sums;
  * `gRp_shift`, `gLp_shift`, `gTheta_shift`:
    `gTheta_partial t (x+1) N = gTheta_partial t x N + gR t x (N+1) − gL t x N`;
  * `gR_cv0`, `gL_cv0`: the two edge terms tend to `0` (`t > 0`, Rocq: `x ∈ [0,1]`);
  * `gauss_period_shift`: if the partial sums at `x ∈ [0,1]` converge to `L`, so do those at
    `x + 1`; `gauss_period_at_1`: at `x = 1` they converge to `θ(t)`
    (`JacobiTheta.theta`), i.e. `Θ_t(1) = θ(t) = Θ_t(0)`.
  All 9 results ported.

  MATHLIB IDENTIFICATIONS. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`),
  `sum_f_R0` a `Finset.range` sum; the edge terms vanish by `Real.tendsto_exp_atBot`.
  Graph edges: `gauss_theta_add_one` (the limit at `x + 1` is `gauss_theta t x`, and
  `GaussPeriodization.gaussPer_add_one` is the `ℤ`-sum form of the same periodicity).

  FINDINGS. All true and correctly stated. The hypotheses `0 ≤ x ≤ 1` are artefacts of the
  geometric domination: the shift identity holds for all `x`, both edge terms tend to `0`
  for every real `x` (`gR_cv0_all`, `gL_cv0_all`), so `gauss_period_shift_all` holds for
  every `x` (and is an `↔`, `gauss_period_shift_iff`). Axioms: L1.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.GaussPeriodization

namespace TDLean.Spectral.GaussPeriodicity

open Real Filter Topology Finset
open TDLean.Spectral.JacobiTheta TDLean.Spectral.GaussPeriodization

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gRp_S. -/
theorem gRp_S (t x : ℝ) (N : ℕ) : gRp t x (N + 1) = gRp t x N + gR t x (N + 1) := by
  simp only [gRp]; rw [sum_range_succ _ (N + 1)]

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gLp_S. -/
theorem gLp_S (t x : ℝ) (N : ℕ) : gLp t x (N + 1) = gLp t x N + gL t x (N + 1) := by
  simp only [gLp]; rw [sum_range_succ _ (N + 1)]

private theorem gR_succ (t x : ℝ) (n : ℕ) : gR t (x + 1) n = gR t x (n + 1) := by
  simp only [gR]; push_cast; ring_nf

private theorem gL_zero (t x : ℝ) : gL t (x + 1) 0 = gR t x 0 := by
  simp only [gL, gR]; push_cast; ring_nf

private theorem gL_succ (t x : ℝ) (n : ℕ) : gL t (x + 1) (n + 1) = gL t x n := by
  simp only [gL]; push_cast; ring_nf

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gRp_shift. -/
theorem gRp_shift (t x : ℝ) (N : ℕ) :
    gRp t (x + 1) N = gRp t x N + gR t x (N + 1) - gR t x 0 := by
  induction N with
  | zero => simp [gRp, gR_succ]
  | succ N ih => rw [gRp_S, ih, gR_succ, gRp_S]; ring

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gLp_shift. -/
theorem gLp_shift (t x : ℝ) (N : ℕ) :
    gLp t (x + 1) N = gR t x 0 + gLp t x N - gL t x N := by
  induction N with
  | zero => simp [gLp, gL_zero]
  | succ N ih => rw [gLp_S, ih, gL_succ, gLp_S]; ring

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gTheta_shift. -/
theorem gTheta_shift (t x : ℝ) (N : ℕ) :
    gTheta_partial t (x + 1) N = gTheta_partial t x N + gR t x (N + 1) - gL t x N := by
  simp only [gTheta_partial, gRp_shift, gLp_shift]; ring

private theorem exp_sq_cv0 (t : ℝ) (ht : 0 < t) (u : ℕ → ℝ)
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun N => Real.exp (-(π * u N ^ 2 * t))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  have h2 := (tendsto_pow_atTop (two_ne_zero)).comp hu
  have := (h2.const_mul_atTop (mul_pos Real.pi_pos ht))
  refine this.congr fun N => ?_
  simp only [Function.comp_apply]; ring

/-- The right edge term tends to `0` for every real `x`. -/
theorem gR_cv0_all (t x : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => gR t x (N + 1)) atTop (𝓝 0) := by
  refine exp_sq_cv0 t ht (fun N => x + ((N + 1 : ℕ) : ℝ)) ?_
  exact tendsto_atTop_add_const_left _ x
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The left edge term tends to `0` for every real `x`. -/
theorem gL_cv0_all (t x : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => gL t x N) atTop (𝓝 0) := by
  have h := exp_sq_cv0 t ht (fun N : ℕ => (N : ℝ) + 1 - x)
    (tendsto_atTop_add_const_right _ (-x)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) |>.congr
        fun N => by ring)
  refine h.congr fun N => ?_
  simp only [gL]; ring_nf

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gR_cv0. -/
theorem gR_cv0 (t x : ℝ) (ht : 0 < t) (_hx0 : 0 ≤ x) :
    Tendsto (fun N : ℕ => gR t x (N + 1)) atTop (𝓝 0) :=
  gR_cv0_all t x ht

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gL_cv0. -/
theorem gL_cv0 (t x : ℝ) (ht : 0 < t) (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    Tendsto (fun N : ℕ => gL t x N) atTop (𝓝 0) :=
  gL_cv0_all t x ht

/-- Shift invariance of the limit for every real `x`. -/
theorem gauss_period_shift_all (t x L : ℝ) (ht : 0 < t)
    (hL : Tendsto (gTheta_partial t x) atTop (𝓝 L)) :
    Tendsto (gTheta_partial t (x + 1)) atTop (𝓝 L) := by
  have h := (hL.add (gR_cv0_all t x ht)).sub (gL_cv0_all t x ht)
  rw [add_zero, sub_zero] at h
  exact h.congr fun N => (gTheta_shift t x N).symm

/-- … and it is an equivalence. -/
theorem gauss_period_shift_iff (t x L : ℝ) (ht : 0 < t) :
    Tendsto (gTheta_partial t (x + 1)) atTop (𝓝 L) ↔
      Tendsto (gTheta_partial t x) atTop (𝓝 L) := by
  refine ⟨fun h => ?_, gauss_period_shift_all t x L ht⟩
  have h' := (h.sub (gR_cv0_all t x ht)).add (gL_cv0_all t x ht)
  rw [sub_zero, add_zero] at h'
  exact h'.congr fun N => by rw [gTheta_shift]; ring

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gauss_period_shift. -/
theorem gauss_period_shift (t x L : ℝ) (ht : 0 < t) (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hL : Tendsto (gTheta_partial t x) atTop (𝓝 L)) :
    Tendsto (gTheta_partial t (x + 1)) atTop (𝓝 L) :=
  gauss_period_shift_all t x L ht hL

/-- ORACLE: spectral-theory/GaussPeriodicity.v : gauss_period_at_1. `Θ_t(1) = θ(t)`. -/
theorem gauss_period_at_1 (t : ℝ) (ht : 0 < t) :
    Tendsto (gTheta_partial t 1) atTop (𝓝 (theta t)) := by
  simpa using gauss_period_shift_all t 0 (theta t) ht (gauss_period_at_0 t ht)

/-- The partial sums at `x + 1` converge to `gauss_theta t x` (`x ∈ [0,1]`). -/
theorem gauss_theta_add_one (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (gTheta_partial t (x + 1)) atTop (𝓝 (gauss_theta t x)) :=
  gauss_period_shift_all t x _ ht (tendsto_gTheta_partial t x ht hx0 hx1)

end TDLean.Spectral.GaussPeriodicity
