/-
  TDLean.Spectral.CRectWindingExt

  ORACLE: spectral-theory/CRectWindingExt.v

  WHAT IS PROVED. All six Rocq results. The exterior complement of wave 13's
  `RectWindingGen.rect_winding_interior`: for `w` off the four lines `Re z = x0, x1`,
  `Im z = y0, y1`, with `x1 − Re w`, `x0 − Re w` of the same sign or `y0 − Im w`, `y1 − Im w` of
  the same sign, the counterclockwise rectangle `x1 + iy0 → x1 + iy1 → x0 + iy1 → x0 + iy0 →
  x1 + iy0` gives `∮ dz/(z − w) = 0` (`rect_winding_exterior`). Route (as in Rocq): the four
  edges by `RectWindingGen.vseg_winding_at`/`hseg_winding_at`; the `log` parts telescope;
  `arctan x + arctan x⁻¹ = ±π/2` by sign (`RectWinding.atan_compl`, `atan_compl_neg`), so it
  depends only on the sign of `x` (`Sv_eq_of_same_sign`), and the eight arctangents cancel in
  pairs (`winding_im_sum`). `rect_winding_off_box`: for a genuine box (`x0 < x1`, `y0 < y1`),
  "off the lines and not strictly inside" implies the sign condition. `winding_pole_right`:
  the pole `5` and the box `[−1, 1]²` give `0`.

  MATHLIB IDENTIFICATIONS. As in `RectWindingGen`: `pathint`, `seg`, `seg'`, `atan`, `ln` are
  `CPathIntegral.pathint`, `seg`/`seg'`, `Real.arctan`, `Real.log`. In mathlib's boundary form
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, corners `x0 + iy0`,
  `x1 + iy1`) the exterior statement is Cauchy's theorem for the rectangle, since `(· − w)⁻¹`
  is holomorphic on the closed rectangle when `w ∉ [[x0, x1]] ×ℂ [[y0, y1]]`
  (`rect_winding_exterior_boundary`); `rect_winding_off_box_eq_boundary` checks that the Rocq
  edge sum and mathlib's boundary expression agree (both `0`) in that case.

  FINDINGS. All true as stated, none vacuous. The four Rocq `Ccont` witnesses are not needed
  (Lean's `pathint` takes none; `RectWindingGen.vseg_wit`/`hseg_wit` show they exist) and are
  dropped. `rect_winding_exterior` needs no `x0 < x1`, `y0 < y1` (the sign condition suffices,
  as in Rocq). The header's remark about the argument principle's peel list is commentary: no
  zero-counting statement is in the file. Axioms: the standard three.
-/
import TDLean.Spectral.RectWindingGen

namespace TDLean.Spectral.CRectWindingExt

open Complex Set TDLean.Spectral.CPathIntegral TDLean.Spectral.RectWinding
  TDLean.Spectral.RectWindingGen
open scoped Interval

/-- ORACLE: spectral-theory/CRectWindingExt.v : atan_compl_neg. -/
theorem atan_compl_neg (x : ℝ) (hx : x < 0) :
    Real.arctan x + Real.arctan x⁻¹ = -(Real.pi / 2) := by
  have h := atan_compl (-x) (by linarith)
  rw [inv_neg, Real.arctan_neg, Real.arctan_neg] at h
  linarith

/-- ORACLE: spectral-theory/CRectWindingExt.v : Sv_eq_of_same_sign.
`arctan x + arctan x⁻¹` depends only on the sign of `x`. -/
theorem Sv_eq_of_same_sign (x y : ℝ) (hxy : 0 < x * y) :
    Real.arctan x + Real.arctan x⁻¹ = Real.arctan y + Real.arctan y⁻¹ := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [atan_compl x hx, atan_compl y hy]
  · rw [atan_compl_neg x hx, atan_compl_neg y hy]

/-- ORACLE: spectral-theory/CRectWindingExt.v : winding_im_sum.
The eight arctangents of the edge integrals cancel when `A, B` or `P, Q` share a sign. -/
theorem winding_im_sum (A B P Q : ℝ) (HA : A ≠ 0) (HB : B ≠ 0) (HP : P ≠ 0) (HQ : Q ≠ 0)
    (Hdisj : 0 < A * B ∨ 0 < P * Q) :
    (Real.arctan (Q / A) - Real.arctan (P / A))
      + (-(Real.arctan (B / Q) - Real.arctan (A / Q))
        + ((Real.arctan (P / B) - Real.arctan (Q / B))
          + -(Real.arctan (A / P) - Real.arctan (B / P)))) = 0 := by
  rw [← inv_div Q A, ← inv_div B Q, ← inv_div P A, ← inv_div P B]
  rcases Hdisj with hab | hpq
  · have E1 := Sv_eq_of_same_sign (Q / A) (B / Q) (by
      rw [show Q / A * (B / Q) = A * B / (A * A) by field_simp]
      exact div_pos hab (mul_self_pos.2 HA))
    have E2 := Sv_eq_of_same_sign (P / A) (P / B) (by
      rw [show P / A * (P / B) = P * P / (A * B) by field_simp]
      exact div_pos (mul_self_pos.2 HP) hab)
    linarith
  · have E1 := Sv_eq_of_same_sign (Q / A) (P / A) (by
      rw [show Q / A * (P / A) = P * Q / (A * A) by field_simp]
      exact div_pos hpq (mul_self_pos.2 HA))
    have E2 := Sv_eq_of_same_sign (B / Q) (P / B) (by
      rw [show B / Q * (P / B) = P * Q / (Q * Q) by field_simp]
      exact div_pos hpq (mul_self_pos.2 HQ))
    linarith

/-- ORACLE: spectral-theory/CRectWindingExt.v : rect_winding_exterior.
`∮ dz/(z − w) = 0` over the rectangle when `w` is off its four lines and `x1 − Re w`,
`x0 − Re w` (or `y0 − Im w`, `y1 − Im w`) share a sign. (The Rocq `Ccont` witnesses are not
needed.) -/
theorem rect_winding_exterior (w : ℂ) (x0 x1 y0 y1 : ℝ)
    (HA : x1 - w.re ≠ 0) (HB : x0 - w.re ≠ 0) (HP : y0 - w.im ≠ 0) (HQ : y1 - w.im ≠ 0)
    (Hdisj : 0 < (x1 - w.re) * (x0 - w.re) ∨ 0 < (y0 - w.im) * (y1 - w.im)) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) (fun z => (z - w)⁻¹) 0 1
      + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) (fun z => (z - w)⁻¹) 0 1))
      = 0 := by
  rw [vseg_winding_at w x1 y0 y1 HA, hseg_winding_at w x1 x0 y1 HQ,
    vseg_winding_at w x0 y1 y0 HB, hseg_winding_at w x0 x1 y0 HP]
  apply Complex.ext
  · simp only [add_re, zero_re]
    rw [ln_sq_comm (y1 - w.im) (x1 - w.re), ln_sq_comm (y0 - w.im) (x1 - w.re),
      ln_sq_comm (x0 - w.re) (y1 - w.im), ln_sq_comm (y0 - w.im) (x0 - w.re)]
    ring
  · simp only [add_im, zero_im]
    exact winding_im_sum _ _ _ _ HA HB HP HQ Hdisj

/-- ORACLE: spectral-theory/CRectWindingExt.v : rect_winding_off_box.
A point off the four lines and not strictly inside the box `[x0, x1] × [y0, y1]` winds `0`. -/
theorem rect_winding_off_box (w : ℂ) (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (HA : x1 - w.re ≠ 0) (HB : x0 - w.re ≠ 0) (HP : y0 - w.im ≠ 0) (HQ : y1 - w.im ≠ 0)
    (Hout : ¬ ((x0 < w.re ∧ w.re < x1) ∧ (y0 < w.im ∧ w.im < y1))) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) (fun z => (z - w)⁻¹) 0 1
      + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) (fun z => (z - w)⁻¹) 0 1))
      = 0 := by
  apply rect_winding_exterior w x0 x1 y0 y1 HA HB HP HQ
  by_cases h1 : w.re < x0
  · left; nlinarith
  by_cases h2 : x1 < w.re
  · left; nlinarith
  right
  have hx0 : x0 < w.re := lt_of_le_of_ne (not_lt.1 h1) (fun h => HB (by rw [h]; ring))
  have hx1 : w.re < x1 := lt_of_le_of_ne (not_lt.1 h2) (fun h => HA (by rw [h]; ring))
  by_cases k1 : w.im < y0
  · nlinarith
  by_cases k2 : y1 < w.im
  · nlinarith
  exfalso
  exact Hout ⟨⟨hx0, hx1⟩, lt_of_le_of_ne (not_lt.1 k1) (fun h => HP (by rw [h]; ring)),
    lt_of_le_of_ne (not_lt.1 k2) (fun h => HQ (by rw [h]; ring))⟩

/-- ORACLE: spectral-theory/CRectWindingExt.v : winding_pole_right.
The pole `5` to the right of the box `[−1, 1]²` winds `0` (contrast
`RectWindingGen.rect_winding_origin`, `2πi`). -/
theorem winding_pole_right :
    pathint (seg ⟨1, -1⟩ ⟨1, 1⟩) (seg' ⟨1, -1⟩ ⟨1, 1⟩) (fun z => (z - ⟨5, 0⟩)⁻¹) 0 1
      + (pathint (seg ⟨1, 1⟩ ⟨-1, 1⟩) (seg' ⟨1, 1⟩ ⟨-1, 1⟩) (fun z => (z - ⟨5, 0⟩)⁻¹) 0 1
      + (pathint (seg ⟨-1, 1⟩ ⟨-1, -1⟩) (seg' ⟨-1, 1⟩ ⟨-1, -1⟩)
          (fun z => (z - ⟨5, 0⟩)⁻¹) 0 1
      + pathint (seg ⟨-1, -1⟩ ⟨1, -1⟩) (seg' ⟨-1, -1⟩ ⟨1, -1⟩)
          (fun z => (z - ⟨5, 0⟩)⁻¹) 0 1))
      = 0 :=
  rect_winding_off_box ⟨5, 0⟩ (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Identifications -/

/-- mathlib's boundary form (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
corners `x0 + iy0`, `x1 + iy1`): a pole outside the closed rectangle contributes `0`. -/
theorem rect_winding_exterior_boundary (w : ℂ) (x0 x1 y0 y1 : ℝ)
    (hw : w ∉ [[x0, x1]] ×ℂ [[y0, y1]]) :
    (∫ x : ℝ in x0..x1, (x + y0 * I - w)⁻¹) - (∫ x : ℝ in x0..x1, (x + y1 * I - w)⁻¹)
      + I • (∫ y : ℝ in y0..y1, (x1 + y * I - w)⁻¹)
      - I • (∫ y : ℝ in y0..y1, (x0 + y * I - w)⁻¹) = 0 := by
  have H : DifferentiableOn ℂ (fun z => (z - w)⁻¹)
      ([[(⟨x0, y0⟩ : ℂ).re, (⟨x1, y1⟩ : ℂ).re]] ×ℂ [[(⟨x0, y0⟩ : ℂ).im, (⟨x1, y1⟩ : ℂ).im]]) :=
    fun z hz => ((differentiableAt_id.sub_const w).inv
      (sub_ne_zero.2 fun h => hw (h ▸ hz))).differentiableWithinAt
  simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ _ _ H

/-- For a genuine box and `w` off its lines and not inside, the Rocq edge sum
(`rect_winding_off_box`) and mathlib's boundary expression coincide: both are `0`. -/
theorem rect_winding_off_box_eq_boundary (w : ℂ) (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1)
    (Hby : y0 < y1) (HA : x1 - w.re ≠ 0) (HB : x0 - w.re ≠ 0) (HP : y0 - w.im ≠ 0)
    (HQ : y1 - w.im ≠ 0) (Hout : ¬ ((x0 < w.re ∧ w.re < x1) ∧ (y0 < w.im ∧ w.im < y1))) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) (fun z => (z - w)⁻¹) 0 1
      + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) (fun z => (z - w)⁻¹) 0 1))
    = (∫ x : ℝ in x0..x1, (x + y0 * I - w)⁻¹) - (∫ x : ℝ in x0..x1, (x + y1 * I - w)⁻¹)
      + I • (∫ y : ℝ in y0..y1, (x1 + y * I - w)⁻¹)
      - I • (∫ y : ℝ in y0..y1, (x0 + y * I - w)⁻¹) := by
  rw [rect_winding_off_box w x0 x1 y0 y1 Hbx Hby HA HB HP HQ Hout,
    rect_winding_exterior_boundary]
  rintro ⟨hre, him⟩
  rw [Set.uIcc_of_le Hbx.le] at hre
  rw [Set.uIcc_of_le Hby.le] at him
  apply Hout
  refine ⟨⟨lt_of_le_of_ne hre.1 ?_, lt_of_le_of_ne hre.2 ?_⟩,
    ⟨lt_of_le_of_ne him.1 ?_, lt_of_le_of_ne him.2 ?_⟩⟩ <;> intro h
  · exact HB (by rw [h]; ring)
  · exact HA (by rw [h]; ring)
  · exact HP (by rw [h]; ring)
  · exact HQ (by rw [h]; ring)

end TDLean.Spectral.CRectWindingExt
