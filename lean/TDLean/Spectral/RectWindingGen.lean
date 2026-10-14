/-
  TDLean.Spectral.RectWindingGen

  ORACLE: spectral-theory/RectWindingGen.v

  WHAT IS PROVED. All thirteen Rocq results. For an axis-parallel rectangle
  `[x0, x1] × [y0, y1]` and a point `w` strictly inside it, the counterclockwise boundary
  `x1 + iy0 → x1 + iy1 → x0 + iy1 → x0 + iy0 → x1 + iy0` gives `∮ dz/(z − w) = 2πi`
  (`rect_winding_interior`). The route is the Rocq one: translating a segment by `−w`
  (`seg_shift`, `seg'_shift`, `mkC_shift`) reduces each edge to wave 4's
  `RectWinding.vseg_winding` / `hseg_winding` (`vseg_winding_at`, `hseg_winding_at`), and the
  eight arctangents pair into four reciprocal pairs, each `π/2` (`RectWinding.atan_compl`).
  `ln_sq_comm` is the commutation of the `ln` arguments; `vseg_ne0`, `hseg_ne0`, `vseg_wit`,
  `hseg_wit`, `Ccont_congr` are the non-vanishing and continuity facts; `rect_winding_origin`
  is the `w = 0` instance (wave 4's `rect_winding`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `C`, `mkC`, `Cminus`, `Cinv`, `pathint`, `seg`, `seg'`,
  `Ccont`, `ln`, `atan` are `ℂ`, `⟨a, b⟩`, `-`, `⁻¹`, `CPathIntegral.pathint` (an interval
  integral for continuous integrands), `seg`/`seg'`, `CIntegral2.Ccont` (`↔ Continuous`),
  `Real.log` (every argument is a sum of squares with a nonzero term), `Real.arctan`.
  * `rect_winding_interior_boundary`: the theorem in the boundary form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (corners `z = x0 + iy0`,
    `w' = x1 + iy1`, `f = (· − w)⁻¹`): there it is `0` for holomorphic `f`; with the pole
    inside it is `2πi`. Generalises `RectWinding.rect_winding_boundary` (pole at `0`).
  * `rect_winding_interior_eq_circleIntegral`: the rectangle integral equals
    `∮ z in C(w, r), (z − w)⁻¹` for every `r ≠ 0`.

  FINDINGS. All true as stated, none vacuous. The four `Ccont` witnesses of
  `vseg_winding_at`, `hseg_winding_at`, `rect_winding_interior`, `rect_winding_origin` are not
  needed (Lean's `pathint` takes none; `vseg_wit`/`hseg_wit` show they always exist under the
  stated hypotheses) and are dropped. `Ccont_congr` is `▸` in Lean. The header's "one `2πi`
  for each zero inside a counting box" is not proved here: the file has one simple pole,
  nothing about zeros of any function. Axioms: the standard three.
-/
import TDLean.Spectral.RectWinding
import TDLean.Spectral.CTruncCauchy

namespace TDLean.Spectral.RectWindingGen

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.RectWinding

/-- ORACLE: spectral-theory/RectWindingGen.v : ln_sq_comm. -/
theorem ln_sq_comm (u v : ℝ) : Real.log (u * u + v * v) = Real.log (v * v + u * u) := by
  rw [add_comm]

/-- ORACLE: spectral-theory/RectWindingGen.v : seg_shift.
    Translating a segment by `−w`. -/
theorem seg_shift (w P Q : ℂ) (u : ℝ) : seg P Q u - w = seg (P - w) (Q - w) u := by
  simp only [seg]; ring

/-- ORACLE: spectral-theory/RectWindingGen.v : seg'_shift. -/
theorem seg'_shift (w P Q : ℂ) (u : ℝ) : seg' P Q u = seg' (P - w) (Q - w) u := by
  simp only [seg']; ring

/-- ORACLE: spectral-theory/RectWindingGen.v : mkC_shift. -/
theorem mkC_shift (w : ℂ) (a b : ℝ) : (⟨a, b⟩ : ℂ) - w = ⟨a - w.re, b - w.im⟩ := by
  apply Complex.ext <;> simp

/-- The integrand of `dz/(z − w)` along a segment is that of `dz/z` along the shifted one. -/
theorem shift_integrand (w P Q : ℂ) :
    (fun u => (seg P Q u - w)⁻¹ * seg' P Q u)
      = fun u => (seg (P - w) (Q - w) u)⁻¹ * seg' (P - w) (Q - w) u := by
  funext u; rw [seg_shift, seg'_shift w]

/-- ORACLE: spectral-theory/RectWindingGen.v : vseg_winding_at.
    `∫ dz/(z − w)` along `a + ip → a + iq`, `a ≠ Re w`. (The Rocq `Ccont` witness is not
    needed.) -/
theorem vseg_winding_at (w : ℂ) (a p q : ℝ) (Ha : a - w.re ≠ 0) :
    pathint (seg ⟨a, p⟩ ⟨a, q⟩) (seg' ⟨a, p⟩ ⟨a, q⟩) (fun z => (z - w)⁻¹) 0 1
      = ⟨2⁻¹ * Real.log ((q - w.im) * (q - w.im) + (a - w.re) * (a - w.re))
          - 2⁻¹ * Real.log ((p - w.im) * (p - w.im) + (a - w.re) * (a - w.re)),
         Real.arctan ((q - w.im) / (a - w.re)) - Real.arctan ((p - w.im) / (a - w.re))⟩ := by
  rw [← vseg_winding (a - w.re) (p - w.im) (q - w.im) Ha]
  unfold pathint
  rw [shift_integrand, mkC_shift, mkC_shift]

/-- ORACLE: spectral-theory/RectWindingGen.v : hseg_winding_at.
    `∫ dz/(z − w)` along `p + ib → q + ib`, `b ≠ Im w`. (The Rocq `Ccont` witness is not
    needed.) -/
theorem hseg_winding_at (w : ℂ) (p q b : ℝ) (Hb : b - w.im ≠ 0) :
    pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => (z - w)⁻¹) 0 1
      = ⟨2⁻¹ * Real.log ((q - w.re) * (q - w.re) + (b - w.im) * (b - w.im))
          - 2⁻¹ * Real.log ((p - w.re) * (p - w.re) + (b - w.im) * (b - w.im)),
         -(Real.arctan ((q - w.re) / (b - w.im)) - Real.arctan ((p - w.re) / (b - w.im)))⟩ := by
  rw [← hseg_winding (p - w.re) (q - w.re) (b - w.im) Hb]
  unfold pathint
  rw [shift_integrand, mkC_shift, mkC_shift]

/-- ORACLE: spectral-theory/RectWindingGen.v : rect_winding_interior.
    The winding number of an axis-parallel rectangle around any interior point `w`:
    the counterclockwise edges `x1 + iy0 → x1 + iy1 → x0 + iy1 → x0 + iy0 → x1 + iy0` give
    `∮ dz/(z − w) = 2πi`. (The four Rocq `Ccont` witnesses are not needed.) -/
theorem rect_winding_interior (w : ℂ) (x0 x1 y0 y1 : ℝ)
    (Hx0 : x0 < w.re) (Hx1 : w.re < x1) (Hy0 : y0 < w.im) (Hy1 : w.im < y1) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) (fun z => (z - w)⁻¹) 0 1
      + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) (fun z => (z - w)⁻¹) 0 1))
      = ⟨0, 2 * Real.pi⟩ := by
  have Ha1 : 0 < x1 - w.re := by linarith
  have Ha0 : 0 < w.re - x0 := by linarith
  have Hb1 : 0 < y1 - w.im := by linarith
  have Hb0 : 0 < w.im - y0 := by linarith
  rw [vseg_winding_at w x1 y0 y1 Ha1.ne', hseg_winding_at w x1 x0 y1 Hb1.ne',
    vseg_winding_at w x0 y1 y0 (by linarith), hseg_winding_at w x0 x1 y0 (by linarith)]
  apply Complex.ext
  · simp only [add_re]
    rw [ln_sq_comm (y1 - w.im) (x1 - w.re), ln_sq_comm (y0 - w.im) (x1 - w.re),
      ln_sq_comm (x0 - w.re) (y1 - w.im), ln_sq_comm (y0 - w.im) (x0 - w.re)]
    ring
  · simp only [add_im]
    have e1 : (y0 - w.im) / (x1 - w.re) = -((w.im - y0) / (x1 - w.re)) := by ring
    have e2 : (x0 - w.re) / (y1 - w.im) = -((w.re - x0) / (y1 - w.im)) := by ring
    have e3 : (y0 - w.im) / (x0 - w.re) = (w.im - y0) / (w.re - x0) := by
      rw [← neg_sub w.im, ← neg_sub w.re, neg_div_neg_eq]
    have e4 : (y1 - w.im) / (x0 - w.re) = -((y1 - w.im) / (w.re - x0)) := by
      rw [← neg_sub w.re, div_neg]
    have e5 : (x1 - w.re) / (y0 - w.im) = -((x1 - w.re) / (w.im - y0)) := by
      rw [← neg_sub w.im, div_neg]
    have e6 : (x0 - w.re) / (y0 - w.im) = (w.re - x0) / (w.im - y0) := by
      rw [← neg_sub w.im, ← neg_sub w.re, neg_div_neg_eq]
    rw [e1, e2, e3, e4, e5, e6]
    simp only [Real.arctan_neg]
    have H1 := atan_compl _ (div_pos Hb1 Ha1)
    have H2 := atan_compl _ (div_pos Hb0 Ha1)
    have H3 := atan_compl _ (div_pos Ha0 Hb1)
    have H4 := atan_compl _ (div_pos Hb0 Ha0)
    rw [inv_div] at H1 H2 H3 H4
    linarith

/-- ORACLE: spectral-theory/RectWindingGen.v : Ccont_congr. -/
theorem Ccont_congr (f g : ℝ → ℂ) (Heq : ∀ u, f u = g u) (Hf : Ccont f) : Ccont g :=
  funext Heq ▸ Hf

/-- ORACLE: spectral-theory/RectWindingGen.v : vseg_ne0. -/
theorem vseg_ne0 (w : ℂ) (a p q u : ℝ) (Ha : a - w.re ≠ 0) :
    seg ⟨a, p⟩ ⟨a, q⟩ u - w ≠ 0 := by
  rw [seg_shift, mkC_shift, mkC_shift]; exact vseg_ne _ _ _ u Ha

/-- ORACLE: spectral-theory/RectWindingGen.v : hseg_ne0. -/
theorem hseg_ne0 (w : ℂ) (p q b u : ℝ) (Hb : b - w.im ≠ 0) :
    seg ⟨p, b⟩ ⟨q, b⟩ u - w ≠ 0 := by
  rw [seg_shift, mkC_shift, mkC_shift]; exact hseg_ne _ _ _ u Hb

/-- ORACLE: spectral-theory/RectWindingGen.v : vseg_wit. -/
theorem vseg_wit (w : ℂ) (a p q : ℝ) (Ha : a - w.re ≠ 0) :
    Ccont fun u => (seg ⟨a, p⟩ ⟨a, q⟩ u - w)⁻¹ * seg' ⟨a, p⟩ ⟨a, q⟩ u :=
  (Ccont_iff _).2 ((((Ccont_seg _ _).sub continuous_const).inv₀
    fun u => vseg_ne0 w a p q u Ha).mul (Ccont_seg' _ _))

/-- ORACLE: spectral-theory/RectWindingGen.v : hseg_wit. -/
theorem hseg_wit (w : ℂ) (p q b : ℝ) (Hb : b - w.im ≠ 0) :
    Ccont fun u => (seg ⟨p, b⟩ ⟨q, b⟩ u - w)⁻¹ * seg' ⟨p, b⟩ ⟨q, b⟩ u :=
  (Ccont_iff _).2 ((((Ccont_seg _ _).sub continuous_const).inv₀
    fun u => hseg_ne0 w p q b u Hb).mul (Ccont_seg' _ _))

/-- ORACLE: spectral-theory/RectWindingGen.v : rect_winding_origin.
    The `w = 0` instance: wave 4's `RectWinding.rect_winding`. -/
theorem rect_winding_origin (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => (z - 0)⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-U, T⟩) (seg' ⟨c, T⟩ ⟨-U, T⟩) (fun z => (z - 0)⁻¹) 0 1
      + (pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩) (fun z => (z - 0)⁻¹) 0 1
      + pathint (seg ⟨-U, -T⟩ ⟨c, -T⟩) (seg' ⟨-U, -T⟩ ⟨c, -T⟩) (fun z => (z - 0)⁻¹) 0 1))
      = ⟨0, 2 * Real.pi⟩ :=
  rect_winding_interior 0 (-U) c (-T) T (by simpa using HU) (by simpa using Hc)
    (by simpa using HT) (by simpa using HT)

/-! ## Identifications -/

/-- `rect_winding_interior` in the boundary form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (corners `x0 + iy0`,
    `x1 + iy1`, `f = (· − w)⁻¹`): with the pole `w` strictly inside it is `2πi`, not `0`. -/
theorem rect_winding_interior_boundary (w : ℂ) (x0 x1 y0 y1 : ℝ)
    (Hx0 : x0 < w.re) (Hx1 : w.re < x1) (Hy0 : y0 < w.im) (Hy1 : w.im < y1) :
    (∫ x : ℝ in x0..x1, (x + y0 * I - w)⁻¹) - (∫ x : ℝ in x0..x1, (x + y1 * I - w)⁻¹)
      + I • (∫ y : ℝ in y0..y1, (x1 + y * I - w)⁻¹)
      - I • (∫ y : ℝ in y0..y1, (x0 + y * I - w)⁻¹) = 2 * Real.pi * I := by
  have Ha1 : x1 - w.re ≠ 0 := by linarith
  have Ha0 : x0 - w.re ≠ 0 := by linarith
  have Hb1 : y1 - w.im ≠ 0 := by linarith
  have Hb0 : y0 - w.im ≠ 0 := by linarith
  have cv : ∀ a p q, a - w.re ≠ 0 →
      Continuous fun u => (seg ⟨a, p⟩ ⟨a, q⟩ u - w)⁻¹ := fun a p q h =>
    ((Ccont_seg _ _).sub continuous_const).inv₀ fun u => vseg_ne0 w a p q u h
  have ch : ∀ p q b, b - w.im ≠ 0 →
      Continuous fun u => (seg ⟨p, b⟩ ⟨q, b⟩ u - w)⁻¹ := fun p q b h =>
    ((Ccont_seg _ _).sub continuous_const).inv₀ fun u => hseg_ne0 w p q b u h
  rw [← hseg_eq_integral (fun z => (z - w)⁻¹) x0 x1 y0 (ch _ _ _ Hb0),
    ← hseg_eq_integral (fun z => (z - w)⁻¹) x0 x1 y1 (ch _ _ _ Hb1),
    ← vseg_eq_integral (fun z => (z - w)⁻¹) x1 y0 y1 (cv _ _ _ Ha1),
    ← vseg_eq_integral (fun z => (z - w)⁻¹) x0 y0 y1 (cv _ _ _ Ha0)]
  have hrev : ∀ P Q : ℂ, (∀ u, seg P Q u - w ≠ 0) →
      pathint (seg Q P) (seg' Q P) (fun z => (z - w)⁻¹) 0 1
        = -pathint (seg P Q) (seg' P Q) (fun z => (z - w)⁻¹) 0 1 := by
    intro P Q hne
    have hc : Continuous fun u => (seg P Q u - w)⁻¹ * seg' P Q u :=
      (((Ccont_seg _ _).sub continuous_const).inv₀ hne).mul (Ccont_seg' _ _)
    have hc' : Continuous fun u => (seg Q P u - w)⁻¹ * seg' Q P u := by
      have hne' : ∀ u, seg Q P u - w ≠ 0 := by
        intro u h; apply hne (1 - u); rw [← h]; simp only [seg]; push_cast; ring
      exact (((Ccont_seg _ _).sub continuous_const).inv₀ hne').mul (Ccont_seg' _ _)
    rw [pathint_eq (f := fun z => (z - w)⁻¹) (gam := seg P Q) (gam' := seg' P Q)
        ((Ccont_iff _).2 hc),
      pathint_eq (f := fun z => (z - w)⁻¹) (gam := seg Q P) (gam' := seg' Q P)
        ((Ccont_iff _).2 hc')]
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u => (seg P Q u - w)⁻¹ * seg' P Q u) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at h1
    have e : (fun u : ℝ => (seg Q P u - w)⁻¹ * seg' Q P u)
        = fun u => -((seg P Q (1 - u) - w)⁻¹ * seg' P Q (1 - u)) := by
      funext u; simp only [seg, seg']; push_cast; ring_nf
    rw [e, intervalIntegral.integral_neg, h1]
  have r2 := hrev ⟨x0, y1⟩ ⟨x1, y1⟩ fun u => hseg_ne0 w _ _ _ u Hb1
  have r3 := hrev ⟨x0, y0⟩ ⟨x0, y1⟩ fun u => vseg_ne0 w _ _ _ u Ha0
  have key := rect_winding_interior w x0 x1 y0 y1 Hx0 Hx1 Hy0 Hy1
  rw [r2, r3] at key
  have : (⟨0, 2 * Real.pi⟩ : ℂ) = 2 * Real.pi * I := by apply Complex.ext <;> simp
  rw [← this, ← key]; ring

/-- The rectangle integral of `(z − w)⁻¹` equals `∮ z in C(w, r), (z − w)⁻¹` for `r ≠ 0`. -/
theorem rect_winding_interior_eq_circleIntegral (w : ℂ) (x0 x1 y0 y1 r : ℝ)
    (Hx0 : x0 < w.re) (Hx1 : w.re < x1) (Hy0 : y0 < w.im) (Hy1 : w.im < y1) (hr : r ≠ 0) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) (fun z => (z - w)⁻¹) 0 1
      + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) (fun z => (z - w)⁻¹) 0 1
      + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) (fun z => (z - w)⁻¹) 0 1))
      = ∮ z in C(w, r), (z - w)⁻¹ := by
  rw [rect_winding_interior w x0 x1 y0 y1 Hx0 Hx1 Hy0 Hy1,
    circleIntegral.integral_sub_center_inv w hr]
  apply Complex.ext <;> simp

end TDLean.Spectral.RectWindingGen
