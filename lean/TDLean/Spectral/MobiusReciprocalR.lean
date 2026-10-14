/-
  TDLean.Spectral.MobiusReciprocalR

  ORACLE: spectral-theory/MobiusReciprocalR.v

  What the Rocq file proves (over the classical `Reals`). Two results:
  * `mu_inverse`: `x ≠ 1 → (1 - x) · (1 - x)⁻¹ = 1`;
  * `mobius_zeta_delta`: for `|x| < 1`, the partial sums `∑_{k≤n} x^k` tend to
    `(1 - x)⁻¹` (`EulerFactorR.geom_limit`), and `(1 - x) · (1 - x)⁻¹ = 1`.

  mathlib identifications. `mu_inverse` is `mul_inv_cancel₀`; the series half is
  `hasSum_geometric_of_abs_lt_one` (`EulerFactorR.geom_hasSum`), transported to Coq's
  `infinite_sum` (inclusive partial sums) by `EulerFactorR.infinite_sum_of_hasSum`.
  `mobius_zeta_delta_hasSum` gives the unconditional-sum form, and
  `hasSum_mul_one_sub` the product statement `(1 - x) · ∑ x^k = 1` as a single `HasSum`.

  Findings. Both statements are correct. The content is the geometric series plus a field
  identity; "ζ * μ = δ" names it, but no arithmetic function, prime or Dirichlet
  convolution appears (the genuine `μ * ζ = 1` is
  `MobiusReciprocal.moebius_mul_zeta`). Axioms: tier L1, as in the Rocq file's classical
  `Reals`.
-/
import TDLean.Spectral.EulerFactorR

namespace TDLean.Spectral.MobiusReciprocalR

open TDLean.Spectral.EulerFactorR

/-- ORACLE: spectral-theory/MobiusReciprocalR.v : mu_inverse. `(1 - x)(1 - x)⁻¹ = 1` for
`x ≠ 1` (`mul_inv_cancel₀`). -/
theorem mu_inverse (x : ℝ) (hx : x ≠ 1) : (1 - x) * (1 - x)⁻¹ = 1 :=
  mul_inv_cancel₀ (sub_ne_zero.2 hx.symm)

/-- ORACLE: spectral-theory/MobiusReciprocalR.v : mobius_zeta_delta. For `|x| < 1`:
`∑_{k≤n} x^k → (1 - x)⁻¹` and `(1 - x)(1 - x)⁻¹ = 1`. -/
theorem mobius_zeta_delta (x : ℝ) (hx : |x| < 1) :
    infinite_sum (fun k => x ^ k) (1 - x)⁻¹ ∧ (1 - x) * (1 - x)⁻¹ = 1 :=
  ⟨geom_limit x hx, mu_inverse x fun h => by subst h; simp at hx⟩

/-- The same with mathlib's unconditional sum. -/
theorem mobius_zeta_delta_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k => x ^ k) (1 - x)⁻¹ ∧ (1 - x) * (1 - x)⁻¹ = 1 :=
  ⟨geom_hasSum x hx, (mobius_zeta_delta x hx).2⟩

/-- The Möbius factor times the geometric series is `1`: `∑ (1 - x) x^k = 1`. -/
theorem hasSum_mul_one_sub (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k => (1 - x) * x ^ k) 1 := by
  have := (geom_hasSum x hx).mul_left (1 - x)
  rwa [(mobius_zeta_delta x hx).2] at this

end TDLean.Spectral.MobiusReciprocalR
