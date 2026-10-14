/-
  TDLean.Spectral.CWinding

  ORACLE: spectral-theory/CWinding.v

  What the Rocq file proves. Four results:
  * `Cintf_const_ab`: `∫ₐᵇ k = (b - a) k`;
  * `arc_over_id`: for `0 < r`, `(arc r θ)⁻¹ · arc' r θ = i`;
  * `arc_int_cont`: hence that integrand is continuous;
  * `winding_dz_z`: `pathint (arc r) (arc' r) Cinv 0 (2π) = 2πi` for `0 < r`.

  mathlib identification. `Cintf` is `∫ x in a..b` (`CIntegral2.Cintf_eq`), and
  `Cintf_const_ab` is `intervalIntegral.integral_const`. `arc r = circleMap 0 r`,
  `arc' r = deriv (circleMap 0 r)` and the full-turn `pathint` is `circleIntegral`
  (`CPathIntegral.pathint_arc_eq_circleIntegral`); so `winding_dz_z` is mathlib's
  `circleIntegral.integral_sub_center_inv` at `c = 0`: `∮ z in C(0, r), z⁻¹ = 2πi`
  (`winding_circleIntegral`, proved both by the Coq route and checked against mathlib).

  Findings. Correct as stated. `0 < r` can be weakened to `r ≠ 0` (`arc_over_id_ne`,
  `winding_dz_z_ne`): for `r < 0` the circle is traversed from the opposite point but still
  counter-clockwise. At `r = 0` the statement is false (the integrand is `0⁻¹ · 0 = 0`,
  `winding_dz_z_zero`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace TDLean.Spectral.CWinding

open Complex TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CWinding.v : Cintf_const_ab.
    `∫ₐᵇ k = (b - a) · k` (mathlib `intervalIntegral.integral_const`). -/
theorem Cintf_const_ab (k : ℂ) (a b : ℝ) : ∫ _ in a..b, k = ((b - a : ℝ) : ℂ) * k := by
  rw [intervalIntegral.integral_const]; rfl

/-- The Coq `Cintf` form of `Cintf_const_ab`. -/
theorem Cintf_const_ab_Cintf (k : ℂ) (a b : ℝ) :
    Cintf (fun _ => k) a b = ((b - a : ℝ) : ℂ) * k := by
  rw [Cintf_eq ((Ccont_iff _).2 continuous_const), Cintf_const_ab]

/-- `arc_over_id` for every `r ≠ 0`. -/
theorem arc_over_id_ne (r θ : ℝ) (hr : r ≠ 0) : (arc r θ)⁻¹ * arc' r θ = I := by
  rw [arc_eq_circleMap, arc'_eq_deriv_circleMap, deriv_circleMap]
  have h : circleMap 0 r θ ≠ 0 := by
    rw [circleMap_zero]; exact mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _)
  field_simp

/-- ORACLE: spectral-theory/CWinding.v : arc_over_id.
    On the circle, `(1/z) · z' = i`: `(arc r θ)⁻¹ · arc' r θ = i` for `0 < r`. -/
theorem arc_over_id (r θ : ℝ) (hr : 0 < r) : (arc r θ)⁻¹ * arc' r θ = I :=
  arc_over_id_ne r θ hr.ne'

/-- ORACLE: spectral-theory/CWinding.v : arc_int_cont.
    For `0 < r`, `u ↦ (arc r u)⁻¹ · arc' r u` is continuous (it is constantly `i`). -/
theorem arc_int_cont (r : ℝ) (hr : 0 < r) : Continuous fun u => (arc r u)⁻¹ * arc' r u := by
  have : (fun u => (arc r u)⁻¹ * arc' r u) = fun _ => I := funext fun u => arc_over_id r u hr
  rw [this]; exact continuous_const

/-- `winding_dz_z` for every `r ≠ 0`. -/
theorem winding_dz_z_ne (r : ℝ) (hr : r ≠ 0) :
    pathint (arc r) (arc' r) (fun z => z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  have hc : (fun u => (arc r u)⁻¹ * arc' r u) = fun _ => I :=
    funext fun u => arc_over_id_ne r u hr
  rw [pathint, hc, Cintf_const_ab_Cintf]
  apply Complex.ext <;> simp

/-- ORACLE: spectral-theory/CWinding.v : winding_dz_z.
    `∫₀^{2π} (arc r u)⁻¹ · arc' r u du = 2πi` for `0 < r` (Coq `mkC 0 (2π)`). -/
theorem winding_dz_z (r : ℝ) (hr : 0 < r) :
    pathint (arc r) (arc' r) (fun z => z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ :=
  winding_dz_z_ne r hr.ne'

/-- mathlib form: `∮ z in C(0, r), z⁻¹ = 2πi` (`r ≠ 0`), via the bridge
    `pathint_arc_eq_circleIntegral`; agrees with `circleIntegral.integral_sub_center_inv`. -/
theorem winding_circleIntegral (r : ℝ) (hr : r ≠ 0) :
    (∮ z in C(0, r), z⁻¹) = 2 * Real.pi * I := by
  have hc : Continuous fun u => (arc r u)⁻¹ * arc' r u := by
    have : (fun u => (arc r u)⁻¹ * arc' r u) = fun _ => I :=
      funext fun u => arc_over_id_ne r u hr
    rw [this]; exact continuous_const
  rw [← pathint_arc_eq_circleIntegral r _ hc, winding_dz_z_ne r hr]
  apply Complex.ext <;> simp

/-- Cross-check against mathlib's own winding integral. -/
theorem winding_circleIntegral_mathlib (r : ℝ) (hr : r ≠ 0) :
    (∮ z in C(0, r), z⁻¹) = 2 * Real.pi * I := by
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hr

/-- Finding: at `r = 0` the winding integral is `0`, not `2πi`. -/
theorem winding_dz_z_zero :
    pathint (arc 0) (arc' 0) (fun z => z⁻¹) 0 (2 * Real.pi) = 0 := by
  have : (fun u => (arc 0 u)⁻¹ * arc' 0 u) = fun _ => (0 : ℂ) := by
    funext u; simp [arc, arc']; rfl
  rw [pathint, this, Cintf_const_ab_Cintf, mul_zero]

end TDLean.Spectral.CWinding
