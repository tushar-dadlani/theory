/-
  TDLean.Spectral.GaussCoeffTrue

  ORACLE: spectral-theory/GaussCoeffTrue.v

  WHAT IS PROVED. For `t > 0` and `m ∈ ℕ`, the cosine Fourier coefficient of the periodised
  Gaussian `Θ_t = GTheta t` (the total limit of `GaussPeriodTotal`) is
  `∫_0^1 Θ_t(x) cos(2πxm) dx = (1/√t) e^{−πm²/t}` (`coeff_true`, for every Rocq
  integrability witness). Rocq route: the uniform geometric tail bound
  `|Θ_t(x) − gTheta_partial t x M| ≤ 2 q^{M+1}/(1 − q)` on `[0, 1]`, `q = e^{−πt}`
  (`gTheta_tail_bound`, `tailseq_cv`) lets the `M`-limit of `GaussCoeffValue.coeff_value` pass
  under the integral. All 11 Rocq results are ported (the witnesses `prT`, `pr_GTc` as defs).

  TRANSCRIPTION. `RiemannInt prh` is `∫ x in 0..1` (`RiemannInt.RiemannInt_eq`);
  `sum_f_R0 f N` is `∑ i ∈ range (N + 1), f i` (`CoqReals.sum_f_R0_eq`); `Un_cv` is
  `Tendsto · atTop (𝓝 ·)`; Rocq `GTheta t Ht x` is `GaussPeriodTotal.GTheta t x`
  (`= ∑' n : ℤ, e^{−π(x+n)²t}`, proof-free). The proof of `coeff_true` here goes through
  `GaussCoeffValue.gauss_theta_cos_coeff` (dominated convergence; `GTheta = gauss_theta` on
  `[0,1]`); the Rocq tail bound is proved separately (`gTheta_tail_bound`).

  BEYOND ROCQ. `coeff_true_int`: the same for every `m ∈ ℤ`; `GTheta_neg`: `Θ_t` is even;
  `sin_coeff_zero`: `∫_0^1 Θ_t(x) sin(2πxm) dx = 0` for `m ∈ ℤ`. Together: every real Fourier
  coefficient of `Θ_t` on `[0, 1]` is identified — the cosine ones are `f̂_t(m)`, the sine
  ones vanish. Nothing about the Fourier series of `Θ_t` converging is in this file.

  FINDINGS. True as stated, not vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussCoeffValue
import TDLean.Spectral.GaussPeriodTotal
import TDLean.Spectral.GaussPeriodDeriv
import TDLean.Spectral.FourierConverge

namespace TDLean.Spectral.GaussCoeffTrue

open Real Filter Topology Finset
open TDLean.Spectral.GaussPeriodization (gTheta_partial gRp gLp gR gL gR_le gL_le gauss_theta
  gaussPer gauss_theta_eq_tsum_int)
open TDLean.Spectral.GaussPeriodTotal (GTheta GTheta_spec GTheta_add_one)
open TDLean.Spectral.GaussPeriodDeriv (geom_tail_est GTheta_cont)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : sum_f_R0_plus. -/
theorem sum_f_R0_plus (a b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (a n + b n) = ∑ n ∈ range (N + 1), a n + ∑ n ∈ range (N + 1), b n :=
  sum_add_distrib

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : gTheta_as_sum. -/
theorem gTheta_as_sum (t x : ℝ) (M : ℕ) :
    gTheta_partial t x M = ∑ n ∈ range (M + 1), (gR t x n + gL t x n) := by
  rw [sum_f_R0_plus]; rfl

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : qlt1. `e^{−πt} < 1`. -/
theorem qlt1 (t : ℝ) (ht : 0 < t) : Real.exp (-(π * t)) < 1 :=
  JacobiTheta.theta_ratio_lt1 t ht

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : qnn. -/
theorem qnn (t : ℝ) : 0 ≤ Real.exp (-(π * t)) := (Real.exp_pos _).le

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : gTheta_tail_bound.
On `[0, 1]`: `|Θ_t(x) − gTheta_partial t x M| ≤ 2 q^{M+1}/(1 − q)`, `q = e^{−πt}`. -/
theorem gTheta_tail_bound (t : ℝ) (ht : 0 < t) (x : ℝ) (M : ℕ) (hx : 0 ≤ x ∧ x ≤ 1) :
    |GTheta t x - gTheta_partial t x M|
      ≤ 2 * Real.exp (-(π * t)) ^ (M + 1) / (1 - Real.exp (-(π * t))) := by
  rw [gTheta_as_sum]
  refine geom_tail_est (fun n => gR t x n + gL t x n) (GTheta t x) 2 _ (qnn t) (qlt1 t ht)
    zero_le_two ?_ (fun n => ?_) M
  · refine (GTheta_spec t x ht).congr fun N => ?_
    rw [gTheta_as_sum]
  · have h1 := gR_le t x n ht hx.1
    have h2 := gL_le t x n ht hx.1 hx.2
    rw [abs_of_nonneg (by unfold gR gL; positivity)]
    linarith

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : tailseq_cv. `2 q^{M+1}/(1 − q) → 0`. -/
theorem tailseq_cv (t : ℝ) (ht : 0 < t) :
    Tendsto (fun M : ℕ => 2 * Real.exp (-(π * t)) ^ (M + 1) / (1 - Real.exp (-(π * t))))
      atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (qnn t) (qlt1 t ht)).comp
    (tendsto_add_atTop_nat 1)).const_mul 2 |>.div_const (1 - Real.exp (-(π * t)))
  simpa using h

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : cont_cosm. -/
theorem cont_cosm (m : ℕ) : Continuous fun x : ℝ => cos (2 * π * x * m) := by fun_prop

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : cont_gTheta_partial. -/
theorem cont_gTheta_partial (t : ℝ) (M : ℕ) : Continuous fun x => gTheta_partial t x M :=
  GaussCoeffValue.continuous_gTheta_partial t M

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : prT.
`gTheta_partial t · M · cos(2π·m)` is Riemann integrable on `[0, 1]` (the witness). -/
noncomputable def prT (t : ℝ) (m M : ℕ) :
    Riemann_integrable (fun x => gTheta_partial t x M * cos (2 * π * x * m)) 0 1 :=
  riemann_integrable_of_continuousOn zero_le_one
    ((cont_gTheta_partial t M).mul (cont_cosm m)).continuousOn

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : pr_GTc.
`Θ_t · cos(2π·m)` is Riemann integrable on `[0, 1]` (the witness). -/
noncomputable def pr_GTc (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Riemann_integrable (fun x => GTheta t x * cos (2 * π * x * m)) 0 1 :=
  riemann_integrable_of_continuousOn zero_le_one
    ((GTheta_cont t ht).mul (cont_cosm m)).continuousOn

/-- `GTheta = gauss_theta` on `[0, 1]`. -/
theorem GTheta_eq_gauss_theta (t x : ℝ) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    GTheta t x = gauss_theta t x :=
  (gauss_theta_eq_tsum_int t x ht hx0 hx1).symm

/-- **`∫_0^1 Θ_t(x) cos(2πxm) dx = (1/√t) e^{−πm²/t}`** over mathlib's integral. -/
theorem coeff_true_integral (t : ℝ) (ht : 0 < t) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, GTheta t x * cos (2 * π * x * m)
      = (Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t)) := by
  rw [← GaussCoeffValue.gauss_theta_cos_coeff t m ht]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [GTheta_eq_gauss_theta t x ht hx.1 hx.2]

/-- ORACLE: spectral-theory/GaussCoeffTrue.v : coeff_true.
For `t > 0`, `m ∈ ℕ` and every integrability witness `prh`:
`∫_0^1 Θ_t(x) cos(2πxm) dx = (1/√t) e^{−πm²/t}`. -/
theorem coeff_true (t : ℝ) (ht : 0 < t) (m : ℕ)
    (prh : Riemann_integrable (fun x => GTheta t x * cos (2 * π * x * m)) 0 1) :
    RiemannInt prh = (Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t)) := by
  rw [RiemannInt_eq, coeff_true_integral t ht m]

/-! ## Beyond Rocq: all real Fourier coefficients of `Θ_t` -/

/-- The cosine coefficients for every `m ∈ ℤ`. -/
theorem coeff_true_int (t : ℝ) (ht : 0 < t) (m : ℤ) :
    ∫ x in (0 : ℝ)..1, GTheta t x * cos (2 * π * x * m)
      = (Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t)) := by
  have e1 : ∀ x : ℝ, cos (2 * π * x * m) = cos (2 * π * x * (m.natAbs : ℕ)) := by
    intro x
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (m : ℝ) with h | h <;> rw [h]
    rw [mul_neg, cos_neg]
  have e2 : (m : ℝ) ^ 2 = ((m.natAbs : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp_rw [e1]
  rw [e2, coeff_true_integral t ht]

/-- `Θ_t` is even. -/
theorem GTheta_neg (t x : ℝ) : GTheta t (-x) = GTheta t x := by
  simp only [GTheta, gaussPer]
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1; funext n
  simp only [Equiv.neg_apply]; push_cast; ring_nf

/-- `Θ_t(1 − x) = Θ_t(x)`. -/
theorem GTheta_one_sub (t x : ℝ) : GTheta t (1 - x) = GTheta t x := by
  rw [show 1 - x = -x + 1 by ring, GTheta_add_one, GTheta_neg]

/-- **The sine coefficients vanish**: `∫_0^1 Θ_t(x) sin(2πxm) dx = 0` for `m ∈ ℤ`. -/
theorem sin_coeff_zero (t : ℝ) (m : ℤ) :
    ∫ x in (0 : ℝ)..1, GTheta t x * sin (2 * π * x * m) = 0 := by
  set F : ℝ → ℝ := fun x => GTheta t x * sin (2 * π * x * m)
  have hF : ∀ x, F (1 - x) = -F x := by
    intro x
    simp only [F, GTheta_one_sub]
    rw [show 2 * π * (1 - x) * m = (m : ℤ) * (2 * π) - 2 * π * x * m by ring,
      sin_int_mul_two_pi_sub]
    ring
  have h := intervalIntegral.integral_comp_sub_left F (1 : ℝ) (a := 0) (b := 1)
  simp only [hF, intervalIntegral.integral_neg, sub_zero, sub_self] at h
  change ∫ x in (0 : ℝ)..1, F x = 0
  linarith

end TDLean.Spectral.GaussCoeffTrue
