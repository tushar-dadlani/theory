/-
  TDLean.Spectral.CGoursatGeom

  ORACLE: spectral-theory/CGoursatGeom.v

  WHAT IS PROVED. All twelve Rocq results: the geometry of the midpoint subdivision of a
  triangle. With `mid a c = (a + c)/2` (`CSegInt.mid`) and `diam v0 v1 v2` the longest side
  (`CGoursatML.diam`): `|z/2| = |z|/2` (`Cmod_scal_half`), `|a - b| = |b - a|`
  (`Cmod_Cminus_sym`), each side is at most the diameter (`diam_e1`–`diam_e3`), an edge that is
  half of a vector of length `≤ d` has length `≤ d/2` (`edge_bound`); each of the four medial
  sub-triangles has diameter at most half the parent's (`diam_sub0`–`diam_sub3`), and the
  corner sub-triangle's new vertices lie within half a diameter of the corner (`vmove_m01`,
  `vmove_m20`).

  MATHLIB IDENTIFICATIONS. `diam v0 v1 v2 = Metric.diam {v0, v1, v2}` (`diam_eq_metric_diam`,
  via `Metric.diam_triple`); `mid a c = midpoint ℝ a c` (`mid_eq_midpoint`). So the halving
  results are statements about mathlib's diameter.

  FINDINGS. True and correctly stated; the halving is in fact an equality for every
  sub-triangle (each side of a medial triangle is exactly half a parent side), recorded as
  `diam_sub3_eq` for the middle triangle. Axioms: the standard three.
-/
import TDLean.Spectral.CGoursatML
import Mathlib.Analysis.Convex.Between

namespace TDLean.Spectral.CGoursatGeom

open TDLean.Spectral.CSegInt TDLean.Spectral.CGoursatML

/-- ORACLE: spectral-theory/CGoursatGeom.v : Cmod_scal_half. -/
theorem Cmod_scal_half (z : ℂ) : ‖((2⁻¹ : ℝ) : ℂ) * z‖ = 2⁻¹ * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- ORACLE: spectral-theory/CGoursatGeom.v : Cmod_Cminus_sym. -/
theorem Cmod_Cminus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_e1. -/
theorem diam_e1 (v0 v1 v2 : ℂ) : ‖v1 - v0‖ ≤ diam v0 v1 v2 := le_max_left _ _

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_e2. -/
theorem diam_e2 (v0 v1 v2 : ℂ) : ‖v2 - v1‖ ≤ diam v0 v1 v2 :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_e3. -/
theorem diam_e3 (v0 v1 v2 : ℂ) : ‖v0 - v2‖ ≤ diam v0 v1 v2 :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- ORACLE: spectral-theory/CGoursatGeom.v : edge_bound. -/
theorem edge_bound (X Y E : ℂ) (d : ℝ) (heq : X - Y = ((2⁻¹ : ℝ) : ℂ) * E) (hE : ‖E‖ ≤ d) :
    ‖X - Y‖ ≤ 2⁻¹ * d := by
  rw [heq, Cmod_scal_half]; linarith

/-! ## Identifications -/

/-- Rocq's `diam` is mathlib's diameter of the vertex set. -/
theorem diam_eq_metric_diam (v0 v1 v2 : ℂ) : diam v0 v1 v2 = Metric.diam {v0, v1, v2} := by
  rw [Metric.diam_triple, diam, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    norm_sub_rev v0 v1, norm_sub_rev v1 v2]
  rw [max_comm ‖v2 - v1‖, ← max_assoc, max_comm ‖v1 - v0‖]

/-- Rocq's `mid` is mathlib's `midpoint ℝ`. -/
theorem mid_eq_midpoint (a c : ℂ) : mid a c = midpoint ℝ a c := by
  rw [mid, midpoint_eq_smul_add, invOf_eq_inv]
  rfl

/-! ## The four sub-triangles -/

private theorem half_eq (X Y E : ℂ) (h : X - Y = ((2⁻¹ : ℝ) : ℂ) * E) :
    ‖X - Y‖ = 2⁻¹ * ‖E‖ := by rw [h, Cmod_scal_half]

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_sub0. -/
theorem diam_sub0 (v0 v1 v2 : ℂ) : diam v0 (mid v0 v1) (mid v2 v0) ≤ 2⁻¹ * diam v0 v1 v2 := by
  refine max_le ?_ (max_le ?_ ?_)
  · exact edge_bound _ _ (v1 - v0) _ (by simp only [mid]; push_cast; ring) (diam_e1 ..)
  · exact edge_bound _ _ (v2 - v1) _ (by simp only [mid]; push_cast; ring) (diam_e2 ..)
  · exact edge_bound _ _ (v0 - v2) _ (by simp only [mid]; push_cast; ring) (diam_e3 ..)

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_sub1. -/
theorem diam_sub1 (v0 v1 v2 : ℂ) : diam (mid v0 v1) v1 (mid v1 v2) ≤ 2⁻¹ * diam v0 v1 v2 := by
  refine max_le ?_ (max_le ?_ ?_)
  · exact edge_bound _ _ (v1 - v0) _ (by simp only [mid]; push_cast; ring) (diam_e1 ..)
  · exact edge_bound _ _ (v2 - v1) _ (by simp only [mid]; push_cast; ring) (diam_e2 ..)
  · exact edge_bound _ _ (v0 - v2) _ (by simp only [mid]; push_cast; ring) (diam_e3 ..)

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_sub2. -/
theorem diam_sub2 (v0 v1 v2 : ℂ) : diam (mid v2 v0) (mid v1 v2) v2 ≤ 2⁻¹ * diam v0 v1 v2 := by
  refine max_le ?_ (max_le ?_ ?_)
  · exact edge_bound _ _ (v1 - v0) _ (by simp only [mid]; push_cast; ring) (diam_e1 ..)
  · exact edge_bound _ _ (v2 - v1) _ (by simp only [mid]; push_cast; ring) (diam_e2 ..)
  · exact edge_bound _ _ (v0 - v2) _ (by simp only [mid]; push_cast; ring) (diam_e3 ..)

/-- ORACLE: spectral-theory/CGoursatGeom.v : diam_sub3. -/
theorem diam_sub3 (v0 v1 v2 : ℂ) :
    diam (mid v0 v1) (mid v1 v2) (mid v2 v0) ≤ 2⁻¹ * diam v0 v1 v2 := by
  refine max_le ?_ (max_le ?_ ?_)
  · exact edge_bound _ _ (v2 - v0) _ (by simp only [mid]; push_cast; ring)
      (by rw [Cmod_Cminus_sym]; exact diam_e3 ..)
  · exact edge_bound _ _ (v0 - v1) _ (by simp only [mid]; push_cast; ring)
      (by rw [Cmod_Cminus_sym]; exact diam_e1 ..)
  · exact edge_bound _ _ (v1 - v2) _ (by simp only [mid]; push_cast; ring)
      (by rw [Cmod_Cminus_sym]; exact diam_e2 ..)

/-- The middle sub-triangle's diameter is exactly half the parent's. -/
theorem diam_sub3_eq (v0 v1 v2 : ℂ) :
    diam (mid v0 v1) (mid v1 v2) (mid v2 v0) = 2⁻¹ * diam v0 v1 v2 := by
  have e1 := half_eq (mid v1 v2) (mid v0 v1) (v2 - v0) (by simp only [mid]; push_cast; ring)
  have e2 := half_eq (mid v2 v0) (mid v1 v2) (v0 - v1) (by simp only [mid]; push_cast; ring)
  have e3 := half_eq (mid v0 v1) (mid v2 v0) (v1 - v2) (by simp only [mid]; push_cast; ring)
  rw [diam, diam, e1, e2, e3, norm_sub_rev v2 v0, norm_sub_rev v0 v1, norm_sub_rev v1 v2,
    mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
  rw [max_comm, max_comm (2⁻¹ * ‖v2 - v1‖), max_assoc, max_comm (2⁻¹ * ‖v0 - v2‖)]

/-! ## Corner moves -/

/-- ORACLE: spectral-theory/CGoursatGeom.v : vmove_m01. -/
theorem vmove_m01 (v0 v1 v2 : ℂ) : ‖mid v0 v1 - v0‖ ≤ 2⁻¹ * diam v0 v1 v2 :=
  edge_bound _ _ (v1 - v0) _ (by simp only [mid]; push_cast; ring) (diam_e1 ..)

/-- ORACLE: spectral-theory/CGoursatGeom.v : vmove_m20. -/
theorem vmove_m20 (v0 v1 v2 : ℂ) : ‖mid v2 v0 - v0‖ ≤ 2⁻¹ * diam v0 v1 v2 :=
  edge_bound _ _ (v2 - v0) _ (by simp only [mid]; push_cast; ring)
    (by rw [Cmod_Cminus_sym]; exact diam_e3 ..)

/-- `diam_sub0`–`diam_sub3` through mathlib's `Metric.diam`. -/
theorem metric_diam_sub3 (v0 v1 v2 : ℂ) :
    Metric.diam ({midpoint ℝ v0 v1, midpoint ℝ v1 v2, midpoint ℝ v2 v0} : Set ℂ) =
      2⁻¹ * Metric.diam ({v0, v1, v2} : Set ℂ) := by
  rw [← diam_eq_metric_diam, ← diam_eq_metric_diam, ← mid_eq_midpoint, ← mid_eq_midpoint,
    ← mid_eq_midpoint, diam_sub3_eq]

end TDLean.Spectral.CGoursatGeom
