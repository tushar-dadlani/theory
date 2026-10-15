/-
  TDLean.Spectral.LaplacePhi

  ORACLE: spectral-theory/LaplacePhi.v

  WHAT IS PROVED. All 11 Rocq results. The headline `laplace_one`: the full Laplace transform
  of the constant `1` is `1/z` on `Re z > 0` (`gfull (fun _ => 1) z = z⁻¹`). Route (Rocq's):
  the truncation `∫_0^T e^{−zt} dt = (e^{−zT} − 1)/(−z)` (`Cint_cexpzt`, `LT_one`, by FTC on
  the antiderivative `e^{−zt}/(−z)`, componentwise `GR_deriv`, `GI_deriv`), `e^{−zn} → 0`
  (`cexpzt_cv0`) and uniqueness of the limit `LT z n → gfull z` (`LaplaceFull.gfull_cv`).
  Helpers: `Un_cv_ext`, `dpl_ext`, `cexpzt_0`, `z_ne0`, `oppz_ne0`.

  TRANSCRIPTION. `Un_cv`/`CUn_cv` are `Tendsto`, `derivable_pt_lim` is `HasDerivAt`, `Cintf`
  is `∫ t in 0..T` (`CIntegral2.Cintf_eq`), `LT`, `gfull`, `lint` are `LaplaceFull`'s, `cexpzt`
  is `CExpKernel`'s (`= exp (z t)`). The section variable `z` with `Hz : 0 < Re z` becomes an
  explicit argument; the witnesses `Hc1`, `Hb1` of `LT_one`, `laplace_one` disappear (Lean's
  `LT`, `gfull` take none).

  MATHLIB / PNT IDENTIFICATIONS (beyond Rocq).
  * `laplace_one_integral`: `∫ t in Ioi 0, exp (−z t) = 1/z`, which is
    `TDLean.PNT.integral_cexp_neg_Ioi` (the repository's PNT proof uses the same fact).
  * `gfull_fNewman_eq`: for Newman's `f(t) = ψ(eᵗ)e^{−t} − 1`, `gfull f z = gNewman z =
    (Φ⁻(z+1) − 1)/(z+1)` (`TDLean.PNT.gNewman_eq`).
  * `newman_g_identity`: the identity the Rocq trailer lists as remaining,
    `g(z) = ∫_0^∞ e^{−(z+1)t} ψ(eᵗ) dt − 1/z` with the `1/z` term being `laplace_one`
    (`TDLean.PNT.mellin_eq_laplace`; the integral is the Mellin transform `∫_1^∞ ψ(x) x^{−s−1}`
    at `s = z + 1`).

  FINDINGS. All true, none vacuous. Unnecessary hypotheses: `Cint_cexpzt` and `LT_one` hold
  for every real `T` and every `z ≠ 0` (`Cint_cexpzt_all`, `LT_one_all`); `GR_deriv`,
  `GI_deriv` need only `z ≠ 0`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.EulerFormula
import TDLean.PNT.GNewman

namespace TDLean.Spectral.LaplacePhi

open Complex Filter Topology Set MeasureTheory TDLean.Spectral.CExpKernel
  TDLean.Spectral.LaplaceFull

/-- ORACLE: spectral-theory/LaplacePhi.v : Un_cv_ext. -/
theorem Un_cv_ext (u v : ℕ → ℝ) (l : ℝ) (Heq : ∀ n, u n = v n)
    (Hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  Hu.congr Heq

/-- ORACLE: spectral-theory/LaplacePhi.v : dpl_ext. -/
theorem dpl_ext (f g : ℝ → ℝ) (t l : ℝ) (Heq : ∀ x, f x = g x) (H : HasDerivAt f l t) :
    HasDerivAt g l t := by
  rwa [show f = g from funext Heq] at H

/-- ORACLE: spectral-theory/LaplacePhi.v : cexpzt_0. -/
theorem cexpzt_0 (w : ℂ) : cexpzt w 0 = 1 := by simp [cexpzt]

/-- ORACLE: spectral-theory/LaplacePhi.v : z_ne0. -/
theorem z_ne0 (z : ℂ) (Hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp at Hz

/-- ORACLE: spectral-theory/LaplacePhi.v : oppz_ne0. -/
theorem oppz_ne0 (z : ℂ) (Hz : 0 < z.re) : -z ≠ 0 := neg_ne_zero.2 (z_ne0 z Hz)

/-- The complex antiderivative: `d/dt (e^{−zt}/(−z)) = e^{−zt}` for `z ≠ 0`. -/
theorem hasDerivAt_antideriv (z : ℂ) (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => cexpzt (-z) u * (-z)⁻¹) (cexpzt (-z) t) t := by
  have h := (hasDerivAt_cexpzt (-z) t).mul_const (-z)⁻¹
  convert h using 1
  field_simp [neg_ne_zero.2 hz]

/-- ORACLE: spectral-theory/LaplacePhi.v : GR_deriv. Real part of the antiderivative. -/
theorem GR_deriv (z : ℂ) (Hz : 0 < z.re) (t : ℝ) :
    HasDerivAt (fun u => (cexpzt (-z) u * (-z)⁻¹).re) (cexpzt (-z) t).re t := by
  have h := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_antideriv z (z_ne0 z Hz) t)
  simp only [Function.comp_def, reCLM_apply] at h
  exact h

/-- ORACLE: spectral-theory/LaplacePhi.v : GI_deriv. Imaginary part of the antiderivative. -/
theorem GI_deriv (z : ℂ) (Hz : 0 < z.re) (t : ℝ) :
    HasDerivAt (fun u => (cexpzt (-z) u * (-z)⁻¹).im) (cexpzt (-z) t).im t := by
  have h := imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_antideriv z (z_ne0 z Hz) t)
  simp only [Function.comp_def, imCLM_apply] at h
  exact h

/-- `∫_0^T e^{−zt} dt = (e^{−zT} − 1)/(−z)` for every `z ≠ 0` and every real `T`. -/
theorem Cint_cexpzt_all (z : ℂ) (hz : z ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, cexpzt (-z) t = (cexpzt (-z) T - 1) * (-z)⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_antideriv z hz x) ((Ccont_cexpzt _).intervalIntegrable _ _),
    cexpzt_0]
  ring

/-- ORACLE: spectral-theory/LaplacePhi.v : Cint_cexpzt.
`∫_0^T e^{−zt} dt = (e^{−zT} − 1)/(−z)` (`Re z > 0`, `T ≥ 0`; neither is needed beyond
`z ≠ 0`: `Cint_cexpzt_all`). -/
theorem Cint_cexpzt (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (_Hcont : Continuous (cexpzt (-z)))
    (_HT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, cexpzt (-z) t = (cexpzt (-z) T - 1) * (-z)⁻¹ :=
  Cint_cexpzt_all z (z_ne0 z Hz) T

/-- `LT 1 z T = (e^{−zT} − 1)/(−z)` for every `z ≠ 0`, every real `T`. -/
theorem LT_one_all (z : ℂ) (hz : z ≠ 0) (T : ℝ) :
    LT (fun _ => 1) z T = (cexpzt (-z) T - 1) * (-z)⁻¹ := by
  rw [LaplaceFull.LT, ← Cint_cexpzt_all z hz T]
  simp only [lint, one_mul]

/-- ORACLE: spectral-theory/LaplacePhi.v : LT_one.
The truncated transform of `1`: `∫_0^T e^{−zt} dt = (e^{−zT} − 1)/(−z)`. -/
theorem LT_one (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (_HT : 0 ≤ T) :
    LT (fun _ => 1) z T = (cexpzt (-z) T - 1) * (-z)⁻¹ :=
  LT_one_all z (z_ne0 z Hz) T

/-- ORACLE: spectral-theory/LaplacePhi.v : cexpzt_cv0. `e^{−zn} → 0` for `Re z > 0`. -/
theorem cexpzt_cv0 (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun n : ℕ => cexpzt (-z) n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := exp_neg_cv0 _ (cv_infty_scal_pos z.re Hz _ cv_infty_INR_loc)
  refine h.congr fun n => ?_
  rw [Cmod_cexpzt, neg_re, neg_mul]

/-- ORACLE: spectral-theory/LaplacePhi.v : laplace_one.
**The Laplace transform of `1` is `1/z`**: `gfull (fun _ => 1) z = z⁻¹` for `Re z > 0`. -/
theorem laplace_one (z : ℂ) (Hz : 0 < z.re) : gfull (fun _ => (1 : ℂ)) z = z⁻¹ := by
  have hne := z_ne0 z Hz
  have hcv := gfull_cv (fun _ => (1 : ℂ)) 1 continuous_const (fun _ => by simp) z Hz
  have hlim : Tendsto (fun n : ℕ => LT (fun _ => (1 : ℂ)) z n) atTop (𝓝 z⁻¹) := by
    have h := ((cexpzt_cv0 z Hz).sub_const 1).mul_const (-z)⁻¹
    have e : ((0 : ℂ) - 1) * (-z)⁻¹ = z⁻¹ := by rw [inv_neg]; ring
    rw [e] at h
    exact h.congr fun n => (LT_one_all z hne n).symm
  exact tendsto_nhds_unique hcv hlim

/-! ## Identifications -/

/-- mathlib form of `laplace_one`: `∫ t in Ioi 0, exp (−z t) = 1/z` (`Re z > 0`). The same fact
is `TDLean.PNT.integral_cexp_neg_Ioi`, used in the repository's proof of the PNT. -/
theorem laplace_one_integral (z : ℂ) (Hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) = 1 / z := by
  have h := laplace_one z Hz
  rw [gfull_eq_integral] at h
  simpa [one_div] using h

/-- Agreement with the PNT development: `laplace_one_integral` is
`TDLean.PNT.integral_cexp_neg_Ioi`. -/
theorem laplace_one_eq_PNT (z : ℂ) (Hz : 0 < z.re) :
    gfull (fun _ => (1 : ℂ)) z = ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) := by
  rw [laplace_one z Hz, TDLean.PNT.integral_cexp_neg_Ioi Hz, one_div]

/-- Newman's `g`: for `f(t) = ψ(eᵗ)e^{−t} − 1` (`TDLean.PNT.fNewmanC`) and `Re z > 0`,
`gfull f z = gNewman z = (Φ⁻(z+1) − 1)/(z+1)` (`TDLean.PNT.gNewman_eq`). -/
theorem gfull_fNewman_eq (z : ℂ) (Hz : 0 < z.re) :
    gfull TDLean.PNT.fNewmanC z = TDLean.PNT.gNewman z := by
  rw [gfull_eq_integral, TDLean.PNT.gNewman_eq Hz]

/-- **Newman's Laplace identity**, the "remaining" item of the Rocq trailer: for `Re z > 0`,
`g(z) = ∫_0^∞ e^{−(z+1)t} ψ(eᵗ) dt − 1/z`, the `1/z` being `gfull 1 z` (`laplace_one`). -/
theorem newman_g_identity (z : ℂ) (Hz : 0 < z.re) :
    gfull TDLean.PNT.fNewmanC z
      = (∫ t in Ioi (0 : ℝ),
          Complex.exp (-(z + 1) * t) * ((TDLean.PNT.psi (Real.exp t) : ℝ) : ℂ))
        - gfull (fun _ => (1 : ℂ)) z := by
  rw [TDLean.PNT.mellin_eq_laplace Hz, laplace_one z Hz, gfull_eq_integral, one_div]
  ring

end TDLean.Spectral.LaplacePhi
