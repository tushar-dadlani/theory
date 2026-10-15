/-
  TDLean.Spectral.GaussThetaTransform

  ORACLE: spectral-theory/GaussThetaTransform.v

  WHAT IS PROVED. All 9 Rocq results and the definition `ee`. For `t > 0`, with
  `ftil t u = Θ_t(u/2π)` the `2π`-periodic Gaussian periodisation and `S_N` its Fourier partial
  sums (`FourierKernelRep.SN`):
  * `SN_ftil_at_0`: `S_N ftil(0) = (1/√t)(1 + 2 Σ_{k=1}^{N} e^{−πk²/t})` (from
    `GaussFourierCoeff.acoef_value`; at `0` every sine vanishes and every cosine is `1`);
  * `theta_transform_limit`: these tend to `ftil t 0 = θ(t)` (pointwise Fourier convergence,
    `FourierConvergeLoc.fourier_pointwise_loc` with the localiser `FourierLocalizeGauss.gloc`);
  * `Rsum_ee_cv`: `Σ_{k=1}^{N} e^{−πk²/t} → Σ_{n≥0} e^{−π(n+1)²/t}`, the half-sum of `θ(1/t)`;
  * `theta_transform`: **`θ(1/t) = √t·θ(t)`**.
  Helpers `Rsum_ext`, `Rsum_scal`, `sum_f_R0_ext`, `Rsum_S_sum`, `ee_S`.

  TRANSCRIPTION. `Rsum f N = f 1 + ⋯ + f N` is `DirichletKernel.Rsum`; `sum_f_R0 f M` is
  `Σ_{k ∈ range (M+1)} f k`; `theta t Ht` is `JacobiTheta.theta t` (a `tsum`, no proof
  argument), and `proj1_sig (theta_half_converges (/t) _)` is `Σ' n, theta_term t⁻¹ n`. The
  section variable `t` and hypothesis `Ht : 0 < t` are explicit arguments. Rocq's
  `theta_transform` also assumes `0 < /t`, which follows from `0 < t`; it is dropped.

  IDENTIFICATIONS. The repository has an independent proof by Poisson summation
  (`JacobiTheta.theta_transform`, from `TDLean.FE.psiNat_transform`); `theta_transform_agree`
  records that the two routes give the same identity. `theta_transform_int`: the identity for
  the `ℤ`-indexed series `Σ_{n∈ℤ} e^{−πn²/t} = √t Σ_{n∈ℤ} e^{−πn²t}`
  (`JacobiTheta.theta_eq_tsum_int`).

  FINDINGS. True; nothing vacuous. The proof route is genuinely Fourier-analytic (pointwise
  convergence of the Fourier series of the periodised Gaussian at `0`, with the coefficients
  computed in closed form), not a restatement of Poisson summation. Axioms: the standard three.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.GaussPeriodTotal
import TDLean.Spectral.GaussPeriodDeriv2
import TDLean.Spectral.FourierKernelRep
import TDLean.Spectral.DirichletKernel
import TDLean.Spectral.FourierConvergeLoc
import TDLean.Spectral.FourierLocalizeGauss
import TDLean.Spectral.GaussFourierCoeff

namespace TDLean.Spectral.GaussThetaTransform

open Real Filter Topology Finset
open TDLean.Spectral.JacobiTheta (theta theta_term tendsto_theta_partial theta_partial)
open TDLean.Spectral.DirichletKernel (Rsum Rsum_eq)
open TDLean.Spectral.FourierKernelRep (SN acoef bcoef)
open TDLean.Spectral.GaussPeriodDeriv2 (ftil ftil_cont ftil_at_0)

/-- ORACLE (definition): spectral-theory/GaussThetaTransform.v : ee. `e^{−πk²/t}`. -/
noncomputable def ee (t : ℝ) (k : ℕ) : ℝ := Real.exp (-(π * (k : ℝ) ^ 2 / t))

/-! ## `Rsum` algebra -/

/-- ORACLE: spectral-theory/GaussThetaTransform.v : Rsum_ext. -/
theorem Rsum_ext (f g : ℕ → ℝ) (N : ℕ) (h : ∀ k, f k = g k) : Rsum f N = Rsum g N := by
  rw [show f = g from funext h]

/-- ORACLE: spectral-theory/GaussThetaTransform.v : Rsum_scal. -/
theorem Rsum_scal (f : ℕ → ℝ) (c : ℝ) (N : ℕ) : Rsum (fun k => c * f k) N = c * Rsum f N := by
  rw [Rsum_eq, Rsum_eq, mul_sum]

/-- ORACLE: spectral-theory/GaussThetaTransform.v : sum_f_R0_ext. -/
theorem sum_f_R0_ext (f g : ℕ → ℝ) (N : ℕ) (h : ∀ k, f k = g k) :
    ∑ k ∈ range (N + 1), f k = ∑ k ∈ range (N + 1), g k := by
  rw [show f = g from funext h]

/-- ORACLE: spectral-theory/GaussThetaTransform.v : Rsum_S_sum. -/
theorem Rsum_S_sum (f : ℕ → ℝ) (M : ℕ) :
    Rsum f (M + 1) = ∑ k ∈ range (M + 1), f (k + 1) := by
  induction M with
  | zero => simp [Rsum]
  | succ M ih => rw [Rsum, ih, sum_range_succ _ (M + 1)]

/-! ## `S_N ftil (0)` in closed form -/

/-- ORACLE: spectral-theory/GaussThetaTransform.v : SN_ftil_at_0.
`S_N ftil(0) = (1/√t)(1 + 2 Σ_{k=1}^{N} e^{−πk²/t})`. -/
theorem SN_ftil_at_0 (t : ℝ) (Ht : 0 < t) (N : ℕ) :
    SN (ftil t) (ftil_cont t Ht) N 0 = (Real.sqrt t)⁻¹ * (1 + 2 * Rsum (ee t) N) := by
  unfold SN
  have hsum : Rsum (fun k => acoef (ftil t) (ftil_cont t Ht) k * cos ((k : ℝ) * 0)
      + bcoef (ftil t) (ftil_cont t Ht) k * sin ((k : ℝ) * 0)) N
      = 2 * (Real.sqrt t)⁻¹ * Rsum (ee t) N := by
    rw [Rsum_ext _ (fun k => 2 * (Real.sqrt t)⁻¹ * ee t k) N fun k => by
      rw [mul_zero, cos_zero, sin_zero, mul_one, mul_zero, add_zero,
        GaussFourierCoeff.acoef_value t Ht k]; unfold ee; ring]
    exact Rsum_scal _ _ N
  rw [hsum, GaussFourierCoeff.acoef_value t Ht 0]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, neg_zero, Real.exp_zero]
  ring

/-- ORACLE: spectral-theory/GaussThetaTransform.v : theta_transform_limit.
`(1/√t)(1 + 2 Σ_{k=1}^{N} e^{−πk²/t}) → θ(t)`. -/
theorem theta_transform_limit (t : ℝ) (Ht : 0 < t) :
    Tendsto (fun N => (Real.sqrt t)⁻¹ * (1 + 2 * Rsum (ee t) N)) atTop (𝓝 (theta t)) := by
  have hfp := FourierConvergeLoc.fourier_pointwise_loc (ftil t) (ftil_cont t Ht) 0
    (FourierLocalizeGauss.gloc t Ht) (FourierLocalizeGauss.gloc_identity t Ht)
  rw [ftil_at_0 t Ht] at hfp
  exact hfp.congr fun N => SN_ftil_at_0 t Ht N

/-- ORACLE: spectral-theory/GaussThetaTransform.v : ee_S. `e^{−π(k+1)²/t}` is the
`k`-th term of the half-sum of `θ(1/t)`. -/
theorem ee_S (t : ℝ) (k : ℕ) : ee t (k + 1) = theta_term t⁻¹ k := by
  rw [ee, theta_term]; push_cast; rw [div_eq_mul_inv]

/-- ORACLE: spectral-theory/GaussThetaTransform.v : Rsum_ee_cv.
`Σ_{k=1}^{N} e^{−πk²/t} → Σ_{n≥0} e^{−π(n+1)²/t}`. -/
theorem Rsum_ee_cv (t : ℝ) (Ht : 0 < t) :
    Tendsto (fun N => Rsum (ee t) N) atTop (𝓝 (∑' n, theta_term t⁻¹ n)) := by
  have h := (tendsto_theta_partial t⁻¹ (inv_pos.2 Ht)).comp (tendsto_sub_atTop_nat 1)
  refine h.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Function.comp_apply, Nat.add_sub_cancel, theta_partial, Rsum_S_sum, ee_S]

/-- ORACLE: spectral-theory/GaussThetaTransform.v : theta_transform.
**`θ(1/t) = √t·θ(t)`** for `t > 0`, by Fourier inversion at `0`. -/
theorem theta_transform (t : ℝ) (Ht : 0 < t) : theta t⁻¹ = Real.sqrt t * theta t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 Ht
  have hlim2 : Tendsto (fun N => (Real.sqrt t)⁻¹ * (1 + 2 * Rsum (ee t) N)) atTop
      (𝓝 ((Real.sqrt t)⁻¹ * theta t⁻¹)) :=
    (((Rsum_ee_cv t Ht).const_mul 2).const_add 1).const_mul _
  have heq := tendsto_nhds_unique (theta_transform_limit t Ht) hlim2
  rw [heq, ← mul_assoc, mul_inv_cancel₀ hst.ne', one_mul]

/-- The Fourier route agrees with the Poisson route `JacobiTheta.theta_transform`. -/
theorem theta_transform_agree (t : ℝ) (Ht : 0 < t) :
    theta t⁻¹ = Real.sqrt t * theta t ∧ theta (1 / t) = Real.sqrt t * theta t :=
  ⟨theta_transform t Ht, JacobiTheta.theta_transform t Ht⟩

/-- The transformation for the `ℤ`-indexed series:
`Σ_{n∈ℤ} e^{−πn²/t} = √t Σ_{n∈ℤ} e^{−πn²t}`. -/
theorem theta_transform_int (t : ℝ) (Ht : 0 < t) :
    ∑' n : ℤ, Complex.exp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (n : ℂ) ^ 2)
      = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-(π : ℂ) * (t : ℂ) * (n : ℂ) ^ 2) := by
  rw [← JacobiTheta.theta_eq_tsum_int t⁻¹ (inv_pos.2 Ht),
    ← JacobiTheta.theta_eq_tsum_int t Ht, theta_transform t Ht]
  push_cast; rfl

end TDLean.Spectral.GaussThetaTransform
