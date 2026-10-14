/-
  TDLean.Spectral.CexpfDeriv

  ORACLE: spectral-theory/CexpfDeriv.v

  WHAT IS PROVED. Both Rocq results: the complex exponential is its own derivative,
  `is_Cderiv Cexpf w (Cexpf w)` (Rocq proves it from the Taylor remainder
  `|e^h - 1 - h| ≤ 3|h|² e^{|h|}` and `e^{w+h} = e^w e^h`), and the chain rule for
  `Cexpf ∘ g`.

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp` (`CexpFull.Cexpf_eq`), `is_Cderiv ↔ HasDerivAt`
  (`Holomorphic.is_Cderiv_iff_hasDerivAt`). `Cexpf_deriv` is `Complex.hasDerivAt_exp`;
  `Cexpf_comp_deriv` is `HasDerivAt.cexp`. A Rocq-shaped proof from the remainder estimate
  (`CexpRemainder.Cexpf_remainder`) is also given (`Cexpf_deriv_of_remainder`), as a check
  that the Rocq route goes through over mathlib.

  FINDINGS. Both true as stated, none vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CexpfDeriv

open Complex Filter Topology

/-- ORACLE: spectral-theory/CexpfDeriv.v : Cexpf_deriv.
    `d/dw e^w = e^w` (mathlib `Complex.hasDerivAt_exp`). -/
theorem Cexpf_deriv (w : ℂ) : HasDerivAt Complex.exp (Complex.exp w) w :=
  Complex.hasDerivAt_exp w

/-- The Rocq statement in its own vocabulary: `is_Cderiv Cexpf w (Cexpf w)`. -/
theorem Cexpf_deriv_coq (w : ℂ) :
    Holomorphic.is_Cderiv CexpFull.Cexpf w (CexpFull.Cexpf w) := by
  rw [Holomorphic.is_Cderiv_iff_hasDerivAt]
  have h : CexpFull.Cexpf = Complex.exp := funext CexpFull.Cexpf_eq
  rw [h]; exact Cexpf_deriv w

/-- The Rocq route: the derivative of `exp` from the quadratic remainder
    `‖e^h - 1 - h‖ ≤ 3‖h‖² e^{‖h‖}` and the addition formula, without `hasDerivAt_exp`. -/
theorem Cexpf_deriv_of_remainder (w : ℂ) : HasDerivAt Complex.exp (Complex.exp w) w := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have key : ∀ h : ℂ, Complex.exp (w + h) - Complex.exp w - h • Complex.exp w
      = Complex.exp w * (Complex.exp h - 1 - h) := by
    intro h; rw [Complex.exp_add, smul_eq_mul]; ring
  simp_rw [key]
  have hB : (fun h : ℂ => Complex.exp h - 1 - h) =O[𝓝 0] (fun h : ℂ => ‖h‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (3 * Real.exp 1) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with h hh
    have hh1 : ‖h‖ < 1 := by simpa using hh
    have := CexpRemainder.Cexpf_remainder h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖Complex.exp h - 1 - h‖ ≤ 3 * ‖h‖ ^ 2 * Real.exp ‖h‖ := this
      _ ≤ 3 * ‖h‖ ^ 2 * Real.exp 1 := by gcongr
      _ = 3 * Real.exp 1 * ‖h‖ ^ 2 := by ring
  have hL : (fun h : ℂ => ‖h‖ ^ 2) =o[𝓝 0] (fun h : ℂ => h) := by
    have h2 := (Asymptotics.isLittleO_pow_id (𝕜 := ℂ) one_lt_two).norm_left
    simpa [norm_pow] using h2
  exact (hB.trans_isLittleO hL).const_mul_left (Complex.exp w)

/-- ORACLE: spectral-theory/CexpfDeriv.v : Cexpf_comp_deriv.
    `(e^{g})'(z) = e^{g z} · g'(z)` (mathlib `HasDerivAt.cexp`). -/
theorem Cexpf_comp_deriv (g : ℂ → ℂ) (z dg : ℂ) (hg : HasDerivAt g dg z) :
    HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * dg) z :=
  hg.cexp

end TDLean.Spectral.CexpfDeriv
