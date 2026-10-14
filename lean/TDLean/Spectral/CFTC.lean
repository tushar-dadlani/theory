/-
  TDLean.Spectral.CFTC

  ORACLE: spectral-theory/CFTC.v

  WHAT IS PROVED. All nine Rocq results. For `gC s x = x^{-s}` and
  `gderivC s x = -s x^{-s-1}` (CZetaTerm): the real and imaginary parts of `x ↦ Cpw x w`
  and of `gderivC s` are continuous at every `x > 0` (`Re_Cpw_cont`, `Im_Cpw_cont`,
  `Re_gderivC_cont`, `Im_gderivC_cont`); hence Riemann integrable on `[a, b]` for
  `0 < a ≤ b` (`Re_gderivC_RI`, `Im_gderivC_RI`, Rocq witnesses in `Type`, built here by
  `RiemannSumGeneral.riemann_integrable_of_continuousOn`); and the componentwise FTC
  `RiemannInt (Re_gderivC_RI …) = Re (gC s b) - Re (gC s a)` (`Re_gC_FTC`, `Im_gC_FTC`),
  packaged as the complex number `CgderivInt` with `CgderivInt = gC s b - gC s a`
  (`gC_FTC`).

  MATHLIB IDENTIFICATIONS. `RiemannInt pr = ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`), so `CgderivInt a b = ∫ x in a..b, gderivC s x`
  (`CgderivInt_eq_integral`) and the C-valued FTC is
  `∫ x in a..b, gderivC s x = gC s b - gC s a` (`integral_gderivC`, by
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`). In mathlib's `cpow`:
  `∫ x in a..b, -s · x^{-s-1} = b^{-s} - a^{-s}` (`integral_cpow_FTC`), and the header's
  consequence `k^{-s} - (k+1)^{-s} = ∫_k^{k+1} s x^{-s-1} dx` (`cpow_sub_succ_eq_integral`).

  FINDINGS. All true as stated. The ordering `a ≤ b` is only needed for Rocq's Riemann
  witnesses: the mathlib FTC holds for any `a, b > 0` (`integral_gderivC`). `0 < a` is
  needed: `x^{-s}` is not differentiable at `0` in general. Axioms: the standard three.
-/
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannSumGeneral

namespace TDLean.Spectral.CFTC

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CPowBase TDLean.Spectral.CZetaTerm
  TDLean.Spectral.RiemannInt TDLean.Spectral.RiemannSumGeneral TDLean.Spectral.ContinuousCoV

section FTC

variable (s : ℂ)

/-- ORACLE: spectral-theory/CFTC.v : Re_Cpw_cont. -/
theorem Re_Cpw_cont (w : ℂ) (x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => (Cpw t w).re) x :=
  (Re_Cpw_deriv x w hx).continuousAt

/-- ORACLE: spectral-theory/CFTC.v : Im_Cpw_cont. -/
theorem Im_Cpw_cont (w : ℂ) (x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => (Cpw t w).im) x :=
  (Im_Cpw_deriv x w hx).continuousAt

/-- `gderivC s` is continuous (as a complex function) at every `x > 0`. -/
theorem gderivC_cont (x : ℝ) (hx : 0 < x) : ContinuousAt (gderivC s) x :=
  continuousAt_const.mul (Cpw_hasDerivAt x (-s - 1) hx).continuousAt

/-- ORACLE: spectral-theory/CFTC.v : Re_gderivC_cont. -/
theorem Re_gderivC_cont (x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => (gderivC s t).re) x :=
  Complex.continuous_re.continuousAt.comp (gderivC_cont s x hx)

/-- ORACLE: spectral-theory/CFTC.v : Im_gderivC_cont. -/
theorem Im_gderivC_cont (x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => (gderivC s t).im) x :=
  Complex.continuous_im.continuousAt.comp (gderivC_cont s x hx)

/-- ORACLE: spectral-theory/CFTC.v : Re_gderivC_RI. A Rocq Riemann-integrability witness
    (`Type`-valued, as in Rocq), for `0 < a ≤ b`. -/
noncomputable def Re_gderivC_RI (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    Riemann_integrable (fun u => (gderivC s u).re) a b :=
  riemann_integrable_of_continuousOn Hab fun x hx =>
    (Re_gderivC_cont s x (by linarith [hx.1])).continuousWithinAt

/-- ORACLE: spectral-theory/CFTC.v : Im_gderivC_RI. -/
noncomputable def Im_gderivC_RI (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    Riemann_integrable (fun u => (gderivC s u).im) a b :=
  riemann_integrable_of_continuousOn Hab fun x hx =>
    (Im_gderivC_cont s x (by linarith [hx.1])).continuousWithinAt

/-- ORACLE: spectral-theory/CFTC.v : Re_gC_FTC. -/
theorem Re_gC_FTC (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    RiemannInt (Re_gderivC_RI s a b Ha Hab) = (gC s b).re - (gC s a).re := by
  rw [RiemannInt_eq]
  exact FTC_antideriv _ (fun t => (gC s t).re) a b Hab
    (fun x h1 _ => Re_gderivC_cont s x (by linarith))
    (fun x hx => RegC_deriv s x (by linarith [hx.1]))

/-- ORACLE: spectral-theory/CFTC.v : Im_gC_FTC. -/
theorem Im_gC_FTC (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    RiemannInt (Im_gderivC_RI s a b Ha Hab) = (gC s b).im - (gC s a).im := by
  rw [RiemannInt_eq]
  exact FTC_antideriv _ (fun t => (gC s t).im) a b Hab
    (fun x h1 _ => Im_gderivC_cont s x (by linarith))
    (fun x hx => ImgC_deriv s x (by linarith [hx.1]))

/-- ORACLE: spectral-theory/CFTC.v : CgderivInt. The C-valued integral, componentwise. -/
noncomputable def CgderivInt (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) : ℂ :=
  ⟨RiemannInt (Re_gderivC_RI s a b Ha Hab), RiemannInt (Im_gderivC_RI s a b Ha Hab)⟩

/-- ORACLE: spectral-theory/CFTC.v : gC_FTC. -/
theorem gC_FTC (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    CgderivInt s a b Ha Hab = gC s b - gC s a :=
  Complex.ext (by rw [sub_re]; exact Re_gC_FTC s a b Ha Hab)
    (by rw [sub_im]; exact Im_gC_FTC s a b Ha Hab)

/-- The complex derivative of `gC s` on `x > 0`. -/
theorem gC_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt (gC s) (gderivC s x) x := by
  have h := Cpw_hasDerivAt x (-s) hx
  simpa [gC, gderivC] using h

/-- The C-valued FTC over mathlib's integral, for any `a, b > 0` (no ordering needed). -/
theorem integral_gderivC (a b : ℝ) (Ha : 0 < a) (Hb : 0 < b) :
    ∫ x in a..b, gderivC s x = gC s b - gC s a := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => gC_hasDerivAt s x (hpos x hx)) ?_
  exact (ContinuousOn.intervalIntegrable fun x hx =>
    (gderivC_cont s x (hpos x hx)).continuousWithinAt)

/-- Rocq's packaged integral is mathlib's interval integral. -/
theorem CgderivInt_eq_integral (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    CgderivInt s a b Ha Hab = ∫ x in a..b, gderivC s x := by
  rw [gC_FTC, integral_gderivC s a b Ha (by linarith)]

/-- The FTC in mathlib's `cpow`: `∫ₐᵇ -s x^{-s-1} dx = b^{-s} - a^{-s}` for `a, b > 0`. -/
theorem integral_cpow_FTC (a b : ℝ) (Ha : 0 < a) (Hb : 0 < b) :
    ∫ x in a..b, -s * (x : ℂ) ^ (-s - 1) = (b : ℂ) ^ (-s) - (a : ℂ) ^ (-s) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  rw [intervalIntegral.integral_congr (g := gderivC s) fun x hx => by
    simp [gderivC, Cpw_eq_cpow (hpos x hx)]]
  rw [integral_gderivC s a b Ha Hb, gC, gC, Cpw_eq_cpow Ha, Cpw_eq_cpow Hb]

/-- The header's consequence: `k^{-s} - (k+1)^{-s} = ∫_k^{k+1} s x^{-s-1} dx`, `k > 0`. -/
theorem cpow_sub_succ_eq_integral (k : ℝ) (hk : 0 < k) :
    (k : ℂ) ^ (-s) - ((k + 1 : ℝ) : ℂ) ^ (-s) = ∫ x in k..k + 1, s * (x : ℂ) ^ (-s - 1) := by
  have h := integral_cpow_FTC s k (k + 1) hk (by linarith)
  rw [show (fun x : ℝ => s * (x : ℂ) ^ (-s - 1)) = fun x : ℝ => -(-s * (x : ℂ) ^ (-s - 1)) by
    funext x; ring, intervalIntegral.integral_neg, h]
  push_cast; ring

end FTC

end TDLean.Spectral.CFTC
