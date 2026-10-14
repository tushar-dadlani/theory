/-
  TDLean.Spectral.CWindingCenter

  ORACLE: spectral-theory/CWindingCenter.v

  WHAT IS PROVED. All three Rocq results: on the circle `carc c r u = c + r e^{iu}` the
  integrand of `dz/(z - c)` is the constant `i` (`carc_over_id`), hence continuous
  (`carc_int_cont`), and `∫₀^{2π} (carc c r u - c)⁻¹ · arc' r u du = 2πi` (`winding_center`),
  for `0 < r`.

  MATHLIB IDENTIFICATIONS. `carc c r = circleMap c r` and `arc' r = deriv (circleMap c r)`
  (`carc_eq_circleMap`, `arc'_eq_deriv_circleMap_center`), so `winding_center` is
  `∮ z in C(c, r), (z - c)⁻¹ = 2πi` (`winding_center_circleIntegral`), mathlib's
  `circleIntegral.integral_sub_center_inv` (cross-checked). The Rocq `Ccont` witness is not
  needed: the integrand is constant.

  FINDINGS. True as stated. `r > 0` can be weakened to `r ≠ 0` (`winding_center_ne`); at
  `r = 0` the integral is `0`. The file header's paragraph about the off-centre pole is stale
  (as the header itself says) and not a result. Axioms: the standard three.
-/
import TDLean.Spectral.CWinding

namespace TDLean.Spectral.CWindingCenter

open Complex TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CWinding

/-- ORACLE: spectral-theory/CWindingCenter.v : carc. The circle of radius `r` about `c`. -/
noncomputable def carc (c : ℂ) (r u : ℝ) : ℂ := c + arc r u

/-- `carc c r = circleMap c r`. -/
theorem carc_eq_circleMap (c : ℂ) (r : ℝ) : carc c r = circleMap c r := by
  funext u
  rw [carc, arc_eq_circleMap]
  simp [circleMap]

/-- The derivative of `carc c r` is `arc' r`, mathlib's `deriv (circleMap c r)`. -/
theorem arc'_eq_deriv_circleMap_center (c : ℂ) (r : ℝ) : arc' r = deriv (circleMap c r) := by
  funext u
  rw [arc'_eq_deriv_circleMap, deriv_circleMap, deriv_circleMap]

theorem carc_over_id_ne (c : ℂ) (r u : ℝ) (hr : r ≠ 0) : (carc c r u - c)⁻¹ * arc' r u = I := by
  rw [carc, add_sub_cancel_left]; exact arc_over_id_ne r u hr

/-- ORACLE: spectral-theory/CWindingCenter.v : carc_over_id.
    `(carc c r u - c)⁻¹ · arc' r u = i` for `0 < r`. -/
theorem carc_over_id (c : ℂ) (r u : ℝ) (hr : 0 < r) : (carc c r u - c)⁻¹ * arc' r u = I :=
  carc_over_id_ne c r u hr.ne'

/-- ORACLE: spectral-theory/CWindingCenter.v : carc_int_cont. -/
theorem carc_int_cont (c : ℂ) (r : ℝ) (hr : 0 < r) :
    Continuous fun u => (carc c r u - c)⁻¹ * arc' r u := by
  have : (fun u => (carc c r u - c)⁻¹ * arc' r u) = fun _ => I :=
    funext fun u => carc_over_id c r u hr
  rw [this]; exact continuous_const

/-- `winding_center` for every `r ≠ 0`. -/
theorem winding_center_ne (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    pathint (carc c r) (arc' r) (fun z => (z - c)⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  have hc : (fun u => (carc c r u - c)⁻¹ * arc' r u) = fun _ => I :=
    funext fun u => carc_over_id_ne c r u hr
  rw [pathint, hc, Cintf_const_ab_Cintf]
  apply Complex.ext <;> simp

/-- ORACLE: spectral-theory/CWindingCenter.v : winding_center.
    `∫₀^{2π} (carc c r u - c)⁻¹ · arc' r u du = 2πi` (Coq `mkC 0 (2π)`) for `0 < r`. -/
theorem winding_center (c : ℂ) (r : ℝ) (hr : 0 < r) :
    pathint (carc c r) (arc' r) (fun z => (z - c)⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ :=
  winding_center_ne c r hr.ne'

/-- mathlib form: `∮ z in C(c, r), (z - c)⁻¹ = 2πi` for `r ≠ 0`. -/
theorem winding_center_circleIntegral (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (∮ z in C(c, r), (z - c)⁻¹) = 2 * Real.pi * I := by
  have hc : Continuous fun u => (carc c r u - c)⁻¹ * arc' r u := by
    have : (fun u => (carc c r u - c)⁻¹ * arc' r u) = fun _ => I :=
      funext fun u => carc_over_id_ne c r u hr
    rw [this]; exact continuous_const
  have h := winding_center_ne c r hr
  rw [pathint, Cintf_eq ((Ccont_iff _).2 hc), carc_eq_circleMap,
    arc'_eq_deriv_circleMap_center c] at h
  rw [circleIntegral, intervalIntegral.integral_congr (g := fun θ =>
    (circleMap c r θ - c)⁻¹ * deriv (circleMap c r) θ) (fun θ _ => by simp [mul_comm]), h]
  apply Complex.ext <;> simp

/-- Cross-check against mathlib's own computation. -/
theorem winding_center_mathlib (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (∮ z in C(c, r), (z - c)⁻¹) = 2 * Real.pi * I :=
  circleIntegral.integral_sub_center_inv c hr

end TDLean.Spectral.CWindingCenter
