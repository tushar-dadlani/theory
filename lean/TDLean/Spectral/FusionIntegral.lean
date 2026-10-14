/-
  TDLean.Spectral.FusionIntegral

  ORACLE: spectral-theory/FusionIntegral.v

  WHAT THE ROCQ FILE PROVES. Two results. `RiemannInt_bound_eq`: a Riemann integral does not
  depend on the integrability witness or on how equal endpoints are written.
  `CgderivInt_Laplace`: for `0 < a ≤ b` and every complex `s`,
  `∫_a^b gderivC s = -s · ∫_{ln a}^{ln b} e^{-st} dt`, where `gderivC s u = -s u^{-s-1}`
  (`CZetaTerm`), the left side is CFTC's componentwise Riemann integral `CgderivInt` and the
  right side is `Cintf` of `cexpzt (-s)` (`t ↦ e^{-st}`). The Rocq proof is the substitution
  `u = e^t` run on real and imaginary parts.

  MATHLIB IDENTIFICATIONS. `RiemannInt pr = ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`), so `RiemannInt_bound_eq` is congruence. `CgderivInt` is
  `∫ x in a..b, gderivC s x` (`CFTC.CgderivInt_eq_integral`), `Cintf` of the continuous
  `cexpzt (-s)` is `∫ t in log a..log b, cexpzt (-s) t` (`CIntegral2.Cintf_eq`), and the
  identity is FusionKernel's `integral_gderivC_eq` (mathlib
  `intervalIntegral.integral_comp_smul_deriv'`). Also stated over mathlib's `cpow`/`exp`
  (`integral_cpow_eq_laplace`), for all `a, b > 0` in either order.

  FINDINGS. True as stated. `a ≤ b` is not needed for the identity (only for Rocq's
  packaged integral `CgderivInt` to be defined). Nothing about ζ here: it is a change of
  variables in one cell integral. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CFTC
import TDLean.Spectral.FusionKernel
import TDLean.Spectral.CIntegral2

namespace TDLean.Spectral.FusionIntegral

open Complex TDLean.Spectral.RiemannInt TDLean.Spectral.CZetaTerm TDLean.Spectral.CFTC
  TDLean.Spectral.CExpKernel TDLean.Spectral.FusionKernel TDLean.Spectral.CIntegral2

/-- ORACLE: spectral-theory/FusionIntegral.v : RiemannInt_bound_eq.
    The Riemann integral depends neither on the witness nor on how equal endpoints are
    presented. -/
theorem RiemannInt_bound_eq (f : ℝ → ℝ) (a a' b b' : ℝ) (pr : Riemann_integrable f a b)
    (pr' : Riemann_integrable f a' b') (ha : a = a') (hb : b = b') :
    RiemannInt pr = RiemannInt pr' := by
  subst ha hb
  rw [RiemannInt_eq, RiemannInt_eq]

/-- ORACLE: spectral-theory/FusionIntegral.v : CgderivInt_Laplace.
    For `0 < a ≤ b`: `∫_a^b gderivC s = -s · ∫_{log a}^{log b} e^{-st} dt` (Rocq's packaged
    integrals `CgderivInt` and `Cintf`). -/
theorem CgderivInt_Laplace (s : ℂ) (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    CgderivInt s a b Ha Hab
      = -s * Cintf (fun t => cexpzt (-s) t) (Real.log a) (Real.log b) := by
  rw [CgderivInt_eq_integral, Cintf_eq (Ccont_cexpzt_coq (-s)),
    integral_gderivC_eq s Ha (by linarith)]

/-- The same identity over mathlib's integrals, `cpow` and `exp`, for any `a, b > 0`:
    `∫_a^b -s u^{-s-1} du = -s ∫_{log a}^{log b} e^{-st} dt`. -/
theorem integral_cpow_eq_laplace (s : ℂ) {a b : ℝ} (Ha : 0 < a) (Hb : 0 < b) :
    ∫ u in a..b, -s * (u : ℂ) ^ (-s - 1)
      = -s * ∫ t in Real.log a..Real.log b, Complex.exp (-s * t) := by
  have h := integral_gderivC_eq s Ha Hb
  have hl : ∫ u in a..b, gderivC s u = ∫ u in a..b, -s * (u : ℂ) ^ (-s - 1) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have : 0 < u := by
      rcases Set.mem_uIcc.1 hu with h | h
      · exact lt_of_lt_of_le Ha h.1
      · exact lt_of_lt_of_le Hb h.1
    simp only [gderivC_Fpow, Fpow_eq_cpow s this]
  rw [← hl, h]
  rfl

end TDLean.Spectral.FusionIntegral
