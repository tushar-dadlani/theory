/-
  TDLean.Spectral.NewmanG

  ORACLE: spectral-theory/NewmanG.v

  WHAT IS PROVED. All three Rocq results.
  * `Cmul_Cinv_l_cancel`: `s⁻¹ (s X) = X` for `s ≠ 0` (mathlib `inv_mul_cancel_left₀`);
  * `CUn_cv_scal_l`: limits commute with a constant left factor (`Tendsto.const_mul`);
  * **`step_transform_cv`**: for `Re s > 1`,
    `Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−st} dt → Φ(s)/s`, from
    `NewmanPhiTerm.newman_phi_term`. Rocq's `CUn_cv` is `Tendsto … atTop (𝓝 _)`
    (`CSeries.CUn_cv_iff`), `Cmul (Cinv s)` is `s⁻¹ * _`.

  BEYOND ROCQ.
  * `step_transform_laplace`: `∫_0^{log(M+2)} ψ(e^t) e^{−st} dt → Φ(s)/s`, and the limit is
    `−ζ'(s)/(s ζ(s))` (`step_transform_neg_logDeriv`).
  * **`newman_g_cv`**: the full Newman bundle the Rocq closing comment only sketches: for
    `Re z > 0`, `∫_0^{log(M+2)} (ψ(e^t) e^{−t} − 1) e^{−zt} dt → Φ(z+1)/(z+1) − 1/z`
    (`= g(z)`), via `∫_0^T e^{−zt} dt = (1 − e^{−zT})/z` (mathlib `integral_exp_mul_complex`).

  FINDINGS. True as stated, not vacuous. As in `NewmanPhiTerm`, the convergence is along the
  discrete upper limits `log(M+2)`; nothing here bounds `g` on `Re z = 0` or performs the
  Tauberian step. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanPhiTerm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.NewmanG

open Complex Finset Filter Topology MeasureTheory
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.CSeries (Cpsum)
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CExpKernel (cexpzt)
open TDLean.Spectral.CIntegral2 (Cintf)

/-- ORACLE: spectral-theory/NewmanG.v : Cmul_Cinv_l_cancel. `s⁻¹ (s X) = X` for `s ≠ 0`. -/
theorem Cmul_Cinv_l_cancel (s X : ℂ) (hs : s ≠ 0) : s⁻¹ * (s * X) = X :=
  inv_mul_cancel_left₀ hs X

/-- ORACLE: spectral-theory/NewmanG.v : CUn_cv_scal_l. `u → l ⇒ k u → k l`. -/
theorem CUn_cv_scal_l (u : ℕ → ℂ) (l k : ℂ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => k * u n) atTop (𝓝 (k * l)) :=
  H.const_mul k

/-- ORACLE: spectral-theory/NewmanG.v : step_transform_cv.
For `Re s > 1`: `Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−st} dt → s⁻¹ Φ(s)`. -/
theorem step_transform_cv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => Cpsum (fun k => ((psi (k + 1) : ℝ) : ℂ)
        * Cintf (fun t => cexpzt (-s) t) (Real.log ((k + 1 : ℕ) : ℝ))
            (Real.log ((k + 2 : ℕ) : ℝ))) M) atTop (𝓝 (s⁻¹ * Phi s)) := by
  have hs : s ≠ 0 := by rintro rfl; norm_num at H
  exact ((NewmanPhiTerm.newman_phi_term s H).const_mul s⁻¹).congr fun M =>
    Cmul_Cinv_l_cancel s _ hs

/-! ## Beyond Rocq: the Laplace form and Newman's `g` -/

/-- `∫_0^{log(M+2)} ψ(e^t) e^{−st} dt → Φ(s)/s` for `Re s > 1` (`ψ = TDLean.PNT.psi`). -/
theorem step_transform_laplace (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) atTop (𝓝 (Phi s / s)) := by
  have hs : s ≠ 0 := by rintro rfl; norm_num at H
  rw [div_eq_inv_mul]
  exact ((NewmanPhiTerm.newman_phi_term_laplace s H).const_mul s⁻¹).congr fun M =>
    Cmul_Cinv_l_cancel s _ hs

/-- The limit is `−ζ'(s)/(s ζ(s))` (`TDLean.Zeta.zetaSeries`). -/
theorem step_transform_neg_logDeriv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s / s)) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv s H]
  exact step_transform_laplace s H

/-- `t ↦ ψ(e^t) e^{−st}` is interval integrable on `[0, log(M+2)]` (cell by cell). -/
theorem intervalIntegrable_psi_exp (s : ℂ) (M : ℕ) :
    IntervalIntegrable (fun t : ℝ => (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) volume
      0 (Real.log ((M + 2 : ℕ) : ℝ)) := by
  have h := IntervalIntegrable.trans_iterate (μ := volume)
    (f := fun t : ℝ => (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t))
    (a := fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (n := M + 1) (fun k _ => by
      simpa [add_assoc, one_add_one_eq_two] using NewmanPhiTerm.intervalIntegrable_exp_cell s k)
  simp only [zero_add, Nat.cast_one, Real.log_one] at h
  rwa [show M + 1 + 1 = M + 2 by omega] at h

/-- `∫_0^T e^{−zt} dt = (1 − e^{−zT})/z` for `z ≠ 0`. -/
theorem integral_exp_neg (z : ℂ) (hz : z ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, exp (-z * t) = (1 - exp (-z * T)) / z := by
  rw [integral_exp_mul_complex (neg_ne_zero.2 hz)]
  simp only [ofReal_zero, mul_zero, exp_zero]
  field_simp
  ring

/-- `∫_0^{log(M+2)} e^{−zt} dt → 1/z` for `Re z > 0`. -/
theorem integral_exp_neg_tendsto (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ), exp (-z * t)) atTop
      (𝓝 (1 / z)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hlog : Tendsto (fun M : ℕ => Real.log ((M + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have he : Tendsto (fun M : ℕ => exp (-z * Real.log ((M + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero,
      sub_zero]
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun M : ℕ => z.re * Real.log ((M + 2 : ℕ) : ℝ)) atTop atTop :=
      hlog.const_mul_atTop hz
    simpa only [neg_mul] using tendsto_neg_atTop_atBot.comp this
  have := (tendsto_const_nhds (x := (1 : ℂ))).sub he |>.div_const z
  rw [sub_zero] at this
  exact this.congr fun M => (integral_exp_neg z hz0 _).symm

/-- **Newman's `g`** (beyond Rocq): for `Re z > 0`,
`∫_0^{log(M+2)} (ψ(e^t) e^{−t} − 1) e^{−zt} dt → Φ(z+1)/(z+1) − 1/z`. -/
theorem newman_g_cv (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        ((TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-(t : ℂ)) - 1) * exp (-z * t)) atTop
      (𝓝 (Phi (z + 1) / (z + 1) - 1 / z)) := by
  have H : 1 < (z + 1).re := by simp; linarith
  refine ((step_transform_laplace (z + 1) H).sub (integral_exp_neg_tendsto z hz)).congr
    fun M => ?_
  rw [← intervalIntegral.integral_sub (intervalIntegrable_psi_exp (z + 1) M)
    (by
      have hc : Continuous fun t : ℝ => exp (-z * t) := by fun_prop
      exact hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [sub_mul, mul_assoc, ← Complex.exp_add, one_mul]
  congr 3
  ring

/-- Newman's `g(z)` limit with `Φ(z+1) = −ζ'(z+1)/ζ(z+1)`. -/
theorem newman_g_cv_neg_logDeriv (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        ((TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-(t : ℂ)) - 1) * exp (-z * t)) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries (z + 1) / TDLean.Zeta.zetaSeries (z + 1) / (z + 1)
        - 1 / z)) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv (z + 1) (by simp; linarith)]
  exact newman_g_cv z hz

end TDLean.Spectral.NewmanG
