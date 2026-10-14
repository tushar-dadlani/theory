/-
  TDLean.Spectral.GaussSqrtStep

  ORACLE: spectral-theory/GaussSqrtStep.v

  WHAT IS PROVED. The square-root step of the Gaussian-integral stack: from the squared
  Wallis asymptotic `(n+1) Wₙ² → π/2` (`WallisAsymptotics.Wallis_sq_asymp`),
  * `Un_cv_ext`, `Un_cv_2np1`, `Un_cv_eventually_eq`: convergence is stable under pointwise
    equality, under the subsequence `2n+1`, and under eventual equality;
  * `ratio_half_cv`: `n/(2n+2) → 1/2`;
  * `wallis_sqrt_cv`: `√(m+1) · Wₘ → √(π/2)`;
  * `sqrt_wallis_2np1_cv`: `√n · W_{2n+1} → √π/2`;
  * `gauss_lower_integral_cv`: `∫_0^{√n} (1 − x²/n)ⁿ dx → √π/2`.
  All 7 results ported.

  MATHLIB IDENTIFICATIONS. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`);
  the three plumbing lemmas are `Tendsto.congr`, `Tendsto.comp` with `2n+1 → ∞`, and
  `Tendsto.congr'` (`EventuallyEq`). Rocq's `RiemannInt (pr n)` is `∫ x in 0..√n` for every
  witness (`RiemannInt.RiemannInt_eq`; `gauss_lower_integral_cv_coq` keeps the witnesses).
  Graph edge: the limit `√π/2` is `∫_0^∞ e^{−x²} dx` (`integral_gaussian_Ioi`), stated as
  `gauss_lower_integral_tendsto_gaussian`.

  FINDINGS. All true and correctly stated. The eventual-equality step (`n ≥ 1`) is not
  needed: `gauss_lower_wallis` holds at `n = 0` too (`GaussWallis.gauss_lower_wallis_all`).
  Axioms: L1.
-/
import TDLean.Spectral.WallisIntegral
import TDLean.Spectral.WallisAsymptotics
import TDLean.Spectral.GaussWallis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace TDLean.Spectral.GaussSqrtStep

open Real Filter Topology TDLean.Spectral.WallisIntegral TDLean.Spectral.WallisAsymptotics
  TDLean.Spectral.GaussWallis

/-- ORACLE: spectral-theory/GaussSqrtStep.v : Un_cv_ext. -/
theorem Un_cv_ext (f g : ℕ → ℝ) (l : ℝ) (hfg : ∀ n, f n = g n)
    (hf : Tendsto f atTop (𝓝 l)) : Tendsto g atTop (𝓝 l) :=
  hf.congr hfg

/-- ORACLE: spectral-theory/GaussSqrtStep.v : Un_cv_2np1. -/
theorem Un_cv_2np1 (u : ℕ → ℝ) (L : ℝ) (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => u (2 * n + 1)) atTop (𝓝 L) :=
  h.comp (tendsto_atTop_mono (fun n => show id n ≤ 2 * n + 1 by simp only [id]; omega)
    tendsto_id)

/-- ORACLE: spectral-theory/GaussSqrtStep.v : Un_cv_eventually_eq. -/
theorem Un_cv_eventually_eq (f g : ℕ → ℝ) (l : ℝ) (N0 : ℕ)
    (heq : ∀ n, N0 ≤ n → f n = g n) (hf : Tendsto f atTop (𝓝 l)) :
    Tendsto g atTop (𝓝 l) :=
  hf.congr' (eventually_atTop.2 ⟨N0, heq⟩)

/-- ORACLE: spectral-theory/GaussSqrtStep.v : ratio_half_cv. `n/(2n+2) → 1/2`. -/
theorem ratio_half_cv : Tendsto (fun n : ℕ => (n : ℝ) / (2 * n + 2)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ - (2 * n + 2 : ℝ)⁻¹) atTop (𝓝 (2⁻¹ - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))
  rw [sub_zero, ← one_div] at h
  refine h.congr fun n => ?_
  have : (0 : ℝ) < 2 * n + 2 := by positivity
  field_simp
  ring

/-- ORACLE: spectral-theory/GaussSqrtStep.v : wallis_sqrt_cv. `√(m+1) · Wₘ → √(π/2)`. -/
theorem wallis_sqrt_cv :
    Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) + 1) * Wallis m) atTop (𝓝 (Real.sqrt (π / 2))) := by
  refine (Real.continuous_sqrt.tendsto _ |>.comp Wallis_sq_asymp).congr fun m => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Wallis_nonneg m)]

/-- ORACLE: spectral-theory/GaussSqrtStep.v : sqrt_wallis_2np1_cv. `√n · W_{2n+1} → √π/2`. -/
theorem sqrt_wallis_2np1_cv :
    Tendsto (fun n : ℕ => Real.sqrt n * Wallis (2 * n + 1)) atTop (𝓝 (Real.sqrt π / 2)) := by
  have ha := Un_cv_2np1 _ _ wallis_sqrt_cv
  have hr := (Real.continuous_sqrt.tendsto _).comp ratio_half_cv
  have hm := hr.mul ha
  have hval : Real.sqrt (1 / 2) * Real.sqrt (π / 2) = Real.sqrt π / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show 1 / 2 * (π / 2) = π / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hval] at hm
  refine hm.congr fun n => ?_
  simp only [Function.comp_apply]
  have hD : (0 : ℝ) < 2 * n + 2 := by positivity
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2
  push_cast
  field_simp
  ring

/-- `gauss_lower_integral_cv` with the integral written in mathlib's form. -/
theorem gauss_lower_integral_cv :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n) atTop
      (𝓝 (Real.sqrt π / 2)) :=
  sqrt_wallis_2np1_cv.congr fun n => (gauss_lower_wallis_all n).symm

/-- ORACLE: spectral-theory/GaussSqrtStep.v : gauss_lower_integral_cv.
`∫_0^{√n} (1 − x²/n)ⁿ dx → √π/2`, for every family of Rocq witnesses. -/
theorem gauss_lower_integral_cv_coq
    (pr : ∀ n : ℕ, RiemannInt.Riemann_integrable (fun x => (1 - x ^ 2 / n) ^ n) 0
      (Real.sqrt n)) :
    Tendsto (fun n => RiemannInt.RiemannInt (pr n)) atTop (𝓝 (Real.sqrt π / 2)) := by
  simp only [RiemannInt.RiemannInt_eq]
  exact gauss_lower_integral_cv

/-- The limit is the Gaussian half-line integral `∫_0^∞ e^{−x²} dx` (mathlib). -/
theorem gauss_lower_integral_tendsto_gaussian :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2))) := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  rw [h]
  exact gauss_lower_integral_cv

end TDLean.Spectral.GaussSqrtStep
