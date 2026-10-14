/-
  TDLean.Spectral.GaussUpperSubst

  ORACLE: spectral-theory/GaussUpperSubst.v

  WHAT IS PROVED. The upper flank of the Gaussian-integral squeeze on bounded intervals:
  `gauss_upper_bound : ∫_0^{√n} e^{−x²} dx ≤ √n · W_{2(n−1)}` for `n ≥ 1`
  (`W` = `WallisIntegral.Wallis`), through
  * `e^{−x²} ≤ (1 + x²/n)^{−n}` (`GaussSqueeze.gauss_upper_pt`);
  * the substitution `x = √n tan θ` on `[0, π/4]`: `gU`, `gU'`, `fU` and their facts
    `gU_val`, `gU0`, `gUpi4`, `gU_deriv`, `cont_gU'`, `cont_fU`, `gU_range`,
    `upper_integrand_eq` (`fU (gU θ) · gU' θ = √n cos^{2(n−1)} θ`);
  * `cos_pos_pi4`, `sin_le_cos_pi4` on `[0, π/4]`; then `∫_0^{π/4} ≤ ∫_0^{π/2}`.
  All 11 results ported (and the 3 definitions).

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim ↔ HasDerivAt`, `continuity_pt ↔ ContinuousAt`
  (`CoqReals`). `gU n = √n · tan` (`gU_eq_tan`, `Real.tan_eq_sin_div_cos`), its derivative
  is `Real.hasDerivAt_tan`'s `1/cos²`. The change of variables is `LocalCoV.cov_local`
  (mathlib's `intervalIntegral.integral_comp_mul_deriv''`); the monotonicity steps are
  `intervalIntegral.integral_mono_on` and `intervalIntegral.integral_mono_interval`.
  `RiemannInt prE` is `∫ x in 0..√n` for every witness (`gauss_upper_bound_coq`).

  FINDINGS. All true and correctly stated. `n ≥ 1` is not needed for the bound: at `n = 0`
  both sides are `0` (`gauss_upper_bound_all`). `gU_deriv`, `cont_gU'` need only
  `cos t ≠ 0`, as stated. Axioms: L1.
-/
import TDLean.Spectral.WallisIntegral
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.GaussWallis
import TDLean.Spectral.GaussSqueeze
import TDLean.Spectral.LocalCoV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace TDLean.Spectral.GaussUpperSubst

open Real MeasureTheory Set TDLean.Spectral.WallisIntegral TDLean.Spectral.GaussWallis
  TDLean.Spectral.GaussSqueeze

/-- ORACLE: spectral-theory/GaussUpperSubst.v : cos_pos_pi4. -/
theorem cos_pos_pi4 (t : ℝ) (h0 : 0 ≤ t) (h4 : t ≤ π / 4) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- ORACLE: spectral-theory/GaussUpperSubst.v : sin_le_cos_pi4. -/
theorem sin_le_cos_pi4 (t : ℝ) (h0 : 0 ≤ t) (h4 : t ≤ π / 4) : Real.sin t ≤ Real.cos t := by
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc := (cos_pos_pi4 t h0 h4).le
  have h2 : 0 ≤ Real.cos (2 * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq t] at h2
  nlinarith

/-- ORACLE (definition): spectral-theory/GaussUpperSubst.v : fU. `u ↦ (1 + u²/n)^{−n}`. -/
noncomputable def fU (n : ℕ) (u : ℝ) : ℝ := ((1 + u ^ 2 / n) ^ n)⁻¹

/-- ORACLE (definition): spectral-theory/GaussUpperSubst.v : gU. `θ ↦ √n · sin θ / cos θ`. -/
noncomputable def gU (n : ℕ) (t : ℝ) : ℝ := Real.sqrt n * (Real.sin t / Real.cos t)

/-- ORACLE (definition): spectral-theory/GaussUpperSubst.v : gU'. `θ ↦ √n / cos² θ`. -/
noncomputable def gU' (n : ℕ) (t : ℝ) : ℝ := Real.sqrt n * (Real.cos t ^ 2)⁻¹

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gU_val. -/
theorem gU_val (n : ℕ) (t : ℝ) : gU n t = Real.sqrt n * (Real.sin t / Real.cos t) := rfl

/-- `gU n = √n · tan`. -/
theorem gU_eq_tan (n : ℕ) : gU n = fun t => Real.sqrt n * Real.tan t := by
  funext t; rw [gU, Real.tan_eq_sin_div_cos]

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gU0. -/
theorem gU0 (n : ℕ) : gU n 0 = 0 := by simp [gU]

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gUpi4. -/
theorem gUpi4 (n : ℕ) : gU n (π / 4) = Real.sqrt n := by
  simp only [gU_eq_tan, Real.tan_pi_div_four, mul_one]

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gU_deriv. -/
theorem gU_deriv (n : ℕ) (t : ℝ) (hc : Real.cos t ≠ 0) : HasDerivAt (gU n) (gU' n t) t := by
  rw [gU_eq_tan, gU', ← one_div]
  exact (Real.hasDerivAt_tan hc).const_mul _

/-- ORACLE: spectral-theory/GaussUpperSubst.v : cont_gU'. -/
theorem cont_gU' (n : ℕ) (t : ℝ) (hc : Real.cos t ≠ 0) : ContinuousAt (gU' n) t := by
  unfold gU'
  exact continuousAt_const.mul
    ((Real.continuous_cos.pow 2).continuousAt.inv₀ (pow_ne_zero 2 hc))

theorem fU_base_pos (n : ℕ) (u : ℝ) : 0 < 1 + u ^ 2 / n := by
  have : 0 ≤ u ^ 2 / n := div_nonneg (sq_nonneg u) n.cast_nonneg
  linarith

/-- ORACLE: spectral-theory/GaussUpperSubst.v : cont_fU. (Continuous for every `n`; Rocq
assumes `0 < n`.) -/
theorem cont_fU (n : ℕ) (_hn : 0 < (n : ℝ)) : Continuous (fU n) := by
  unfold fU
  exact Continuous.inv₀ (by fun_prop) fun u => pow_ne_zero n (fU_base_pos n u).ne'

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gU_range. -/
theorem gU_range (n : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h4 : t ≤ π / 4) :
    0 ≤ gU n t ∧ gU n t ≤ Real.sqrt n := by
  have hc := cos_pos_pi4 t h0 h4
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsc := sin_le_cos_pi4 t h0 h4
  have hq0 : 0 ≤ Real.sin t / Real.cos t := div_nonneg hs hc.le
  have hq1 : Real.sin t / Real.cos t ≤ 1 := (div_le_one hc).2 hsc
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hq0, ?_⟩
  calc gU n t ≤ Real.sqrt n * 1 := mul_le_mul_of_nonneg_left hq1 (Real.sqrt_nonneg _)
    _ = Real.sqrt n := mul_one _

/-- ORACLE: spectral-theory/GaussUpperSubst.v : upper_integrand_eq.
`fU (gU θ) · gU' θ = √n · cos^{2(n−1)} θ` for `n ≥ 1`, `cos θ > 0`. -/
theorem upper_integrand_eq (n : ℕ) (hn1 : 1 ≤ n) (hn : 0 < (n : ℝ)) (t : ℝ)
    (hc : 0 < Real.cos t) :
    fU n (gU n t) * gU' n t = Real.sqrt n * Real.cos t ^ (2 * (n - 1)) := by
  have hcne := hc.ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hb : 1 + gU n t ^ 2 / n = (Real.cos t ^ 2)⁻¹ := by
    rw [gU, mul_pow, div_pow, hsq]
    field_simp
    linarith [Real.sin_sq_add_cos_sq t]
  rw [fU, hb, inv_pow, inv_inv, gU', ← pow_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  field_simp

/-- `gauss_upper_bound` for every `n` (at `n = 0` both sides are `0`). -/
theorem gauss_upper_bound_all (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.sqrt n, Real.exp (-x ^ 2) ≤ Real.sqrt n * Wallis (2 * (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  have hn : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hpi := Real.pi_pos
  have hsn := Real.sqrt_nonneg (n : ℝ)
  -- Step A: `e^{−x²} ≤ fU`.
  have hA : ∫ x in (0 : ℝ)..Real.sqrt n, Real.exp (-x ^ 2) ≤
      ∫ x in (0 : ℝ)..Real.sqrt n, fU n x :=
    intervalIntegral.integral_mono_on hsn ((by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-x ^ 2)).intervalIntegrable _ _) ((cont_fU n hn).intervalIntegrable _ _)
      fun x _ => gauss_upper_pt n x hn
  -- Step B: the substitution `x = √n tan θ`.
  have hB := LocalCoV.cov_local (gU n) (gU' n) (fU n) 0 (π / 4) (by positivity)
    (fun t h0 h4 => gU_deriv n t (cos_pos_pi4 t h0 h4).ne')
    (fun t h0 h4 => cont_gU' n t (cos_pos_pi4 t h0 h4).ne')
    (fun t h0 h4 => by rw [gU0, gUpi4]; exact gU_range n t h0 h4)
    (fun u _ _ => (cont_fU n hn).continuousAt)
  rw [gU0, gUpi4] at hB
  have hC : ∫ t in (0 : ℝ)..π / 4, fU n (gU n t) * gU' n t =
      ∫ t in (0 : ℝ)..π / 4, Real.sqrt n * Real.cos t ^ (2 * (n - 1)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact upper_integrand_eq n hn1 hn t (cos_pos_pi4 t ht.1 ht.2)
  -- Step C: extend `[0, π/4]` to `[0, π/2]`.
  have hD : ∫ t in (0 : ℝ)..π / 4, Real.sqrt n * Real.cos t ^ (2 * (n - 1)) ≤
      ∫ t in (0 : ℝ)..π / 2, Real.sqrt n * Real.cos t ^ (2 * (n - 1)) := by
    refine intervalIntegral.integral_mono_interval le_rfl (by positivity)
      (by linarith : π / 4 ≤ π / 2) ?_
      ((by fun_prop : Continuous fun t => Real.sqrt n * Real.cos t ^ (2 * (n - 1)))
        |>.intervalIntegrable _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg hsn (pow_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1], ht.2⟩) _)
  rw [intervalIntegral.integral_const_mul (Real.sqrt n) (fun t => Real.cos t ^ (2 * (n - 1)))
    (a := 0) (b := π / 2), cos_pow_int] at hD
  linarith

/-- ORACLE: spectral-theory/GaussUpperSubst.v : gauss_upper_bound.
`∫_0^{√n} e^{−x²} dx ≤ √n · W_{2(n−1)}` for `n ≥ 1`. -/
theorem gauss_upper_bound (n : ℕ) (_hn1 : 1 ≤ n) :
    ∫ x in (0 : ℝ)..Real.sqrt n, Real.exp (-x ^ 2) ≤ Real.sqrt n * Wallis (2 * (n - 1)) :=
  gauss_upper_bound_all n

/-- `gauss_upper_bound` for every Rocq witness, as in Rocq. -/
theorem gauss_upper_bound_coq (n : ℕ) (hn1 : 1 ≤ n)
    (prE : RiemannInt.Riemann_integrable (fun x => Real.exp (-x ^ 2)) 0 (Real.sqrt n)) :
    RiemannInt.RiemannInt prE ≤ Real.sqrt n * Wallis (2 * (n - 1)) := by
  rw [RiemannInt.RiemannInt_eq]; exact gauss_upper_bound n hn1

end TDLean.Spectral.GaussUpperSubst
