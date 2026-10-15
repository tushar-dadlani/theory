/-
  TDLean.Spectral.MellinKernel

  ORACLE: spectral-theory/MellinKernel.v

  WHAT IS PROVED. All 6 Rocq lemmas/theorems. The Mellin kernel scaling
      `mellin a c = ∫₀^∞ t^{a−1} e^{−ct} dt = c^{−a} · Γ(a)`    (`mellin_scale`, `a, c > 0`),
  with Rocq's helpers: `(xy)^z = x^z y^z` (`Rpower_mult_base`), pulling a constant out of an
  integral (`RInt_scal_val`), the pointwise substitution identity
  `gnk a 1 (ct) · c = c^a · gnk a c t` (`gnk_scale_pt`), and two sequence lemmas
  (`cv_infty_scale`, `Un_cv_scale0`).

  TRANSCRIPTION. `Rpower` is `rpow` (positive bases), `Riemann_integrable`/`RiemannInt` are
  `IntervalIntegrable`/`∫ x in a..b`, `cv_infty u` is `Tendsto u atTop atTop`, `Un_cv u l` is
  `Tendsto u atTop (𝓝 l)` (`CoqReals`). `mellin`, `Gam` are `GammaReal`'s (no proof
  arguments). Rocq's proof substitutes `x = ct` on `[ε_k, A_k]` and assembles the two improper
  limits; here `mellin_scale` follows from `GammaReal.mellin_eq_Gamma`
  (`mellin a c = (1/c)^a Γ(a)`, mathlib's `integral_rpow_mul_exp_neg_mul_Ioi`) and
  `GammaReal.Gam_eq_Gamma`. `gnk_scale_pt` is still proved directly.

  BEYOND ROCQ. `mellin_scale_Gamma`: `mellin a c = c^{−a} · Real.Gamma a`.

  FINDINGS. All true as stated, none vacuous. `RInt_scal_val` needs neither integrability nor
  `a ≤ b`; `Un_cv_scale0` and `cv_infty_scale` are `Tendsto.const_mul`/`const_mul_atTop`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.LocalCoV

namespace TDLean.Spectral.MellinKernel

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.GammaReal (gnk mellin Gam mellin_eq_Gamma Gam_eq_Gamma)

/-- ORACLE: spectral-theory/MellinKernel.v : Rpower_mult_base. `(xy)^z = x^z y^z`, `x, y > 0`. -/
theorem Rpower_mult_base (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ z = x ^ z * y ^ z :=
  mul_rpow hx.le hy.le

/-- ORACLE: spectral-theory/MellinKernel.v : RInt_scal_val.
`∫ₐᵇ k f = k ∫ₐᵇ f` (the integrability witnesses and `a ≤ b` are not needed). -/
theorem RInt_scal_val (f : ℝ → ℝ) (k a b : ℝ) (_hf : IntervalIntegrable f volume a b)
    (_hkf : IntervalIntegrable (fun x => k * f x) volume a b) (_hab : a ≤ b) :
    ∫ x in a..b, k * f x = k * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul k f

/-- ORACLE: spectral-theory/MellinKernel.v : gnk_scale_pt.
`gnk a 1 (ct) · c = c^a · gnk a c t` for `c, t > 0`. -/
theorem gnk_scale_pt (a c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    gnk a 1 (c * t) * c = c ^ a * gnk a c t := by
  have hca : c ^ (a - 1) * c = c ^ a := by
    rw [← rpow_add_one hc.ne']; ring_nf
  rw [gnk, gnk, Rpower_mult_base c t (a - 1) hc ht, one_mul, ← hca]
  ring

/-- ORACLE: spectral-theory/MellinKernel.v : cv_infty_scale. -/
theorem cv_infty_scale (d : ℝ) (hd : 0 < d) (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun k => d * u k) atTop atTop :=
  hu.const_mul_atTop hd

/-- ORACLE: spectral-theory/MellinKernel.v : Un_cv_scale0. -/
theorem Un_cv_scale0 (d : ℝ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => d * u k) atTop (𝓝 0) := by
  simpa using hu.const_mul d

/-- `mellin a c = c^{−a} · Γ(a)` with mathlib's `Real.Gamma`. -/
theorem mellin_scale_Gamma (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    mellin a c = c ^ (-a) * Real.Gamma a := by
  rw [mellin_eq_Gamma a c ha hc, one_div, inv_rpow hc.le, rpow_neg hc.le]

/-- ORACLE: spectral-theory/MellinKernel.v : mellin_scale.
**`∫₀^∞ t^{a−1} e^{−ct} dt = c^{−a} · Γ(a)`** for `a, c > 0`. -/
theorem mellin_scale (a c : ℝ) (Ha : 0 < a) (Hc : 0 < c) : mellin a c = c ^ (-a) * Gam a := by
  rw [mellin_scale_Gamma a c Ha Hc, Gam_eq_Gamma a Ha]

end TDLean.Spectral.MellinKernel
