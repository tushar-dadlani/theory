/-
  TDLean.Spectral.CauchyRectangle

  ORACLE: spectral-theory/CauchyRectangle.v

  WHAT IS PROVED. One result, `rect_cauchy`: for an entire `h` (a complex derivative at every
  point, plus `CcontC h`), the boundary integral around the closed polygon
  `P0 → P1 → P2 → P3 → P0` vanishes,
  `seg_int h P0 P1 + seg_int h P1 P2 + seg_int h P2 P3 + seg_int h P3 P0 = 0`.
  Rocq's proof (ported verbatim): split into the Goursat triangles `(P0,P1,P2)` and
  `(P0,P2,P3)` (`CGoursat.goursat_seg_int`); the diagonal `P0–P2` cancels
  (`CSegInt.seg_reverse`).

  TRANSCRIPTION. `seg_int h Hcont a b` is `CSegInt.seg_int h a b` (the witness `Hcont` is not
  an argument there); `is_Cderiv h z d` is `HasDerivAt h d z` (`DICTIONARY.md`).

  MATHLIB IDENTIFICATIONS.
  * For the axis-parallel rectangle with opposite corners `z`, `w` (`P0 = z`,
    `P1 = w.re + i z.im`, `P2 = w`, `P3 = z.re + i w.im`) and `h` continuous, the Rocq
    boundary sum is exactly mathlib's rectangle-boundary expression
    `∫ h(x + i z.im) − ∫ h(x + i w.im) + i ∫ h(w.re + iy) − i ∫ h(z.re + iy)`
    (`rect_seg_int_eq_boundary`, via `RectWinding.hseg_eq_integral`/`vseg_eq_integral`).
  * Hence `rect_cauchy` at a rectangle is mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` for entire `h`
    (`rect_cauchy_boundary`, derived from the Rocq statement; and
    `rect_cauchy_eq_mathlib`, the same equation obtained from mathlib).

  FINDINGS. True as stated, not vacuous. The name says "rectangle" but the statement is for
  an arbitrary closed quadrilateral `P0 P1 P2 P3` (not necessarily convex, possibly
  self-intersecting or degenerate) — strictly more than a rectangle; it holds because `h` is
  entire. `CcontC h` is redundant (an entire function is continuous):
  `rect_cauchy_of_differentiable`. Rocq "standard classical-Reals only"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursat
import TDLean.Spectral.RectWinding

namespace TDLean.Spectral.CauchyRectangle

open Complex TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
open scoped Interval

/-- ORACLE: spectral-theory/CauchyRectangle.v : rect_cauchy.
**Cauchy's theorem for a closed quadrilateral**: for an entire `h`, the boundary integral
around `P0 → P1 → P2 → P3 → P0` vanishes (any four points, not only rectangles). -/
theorem rect_cauchy (h : ℂ → ℂ) (Hcont : CcontC h) (Hhol : ∀ z, ∃ d, HasDerivAt h d z)
    (P0 P1 P2 P3 : ℂ) :
    seg_int h P0 P1 + (seg_int h P1 P2 + (seg_int h P2 P3 + seg_int h P3 P0)) = 0 := by
  have G1 := CGoursat.goursat_seg_int h Hcont Hhol P0 P1 P2
  have G2 := CGoursat.goursat_seg_int h Hcont Hhol P0 P2 P3
  have hrev : seg_int h P2 P0 = -seg_int h P0 P2 := by
    rw [seg_int_eq (continuous_seg_of_CcontC Hcont _ _),
      seg_int_eq (continuous_seg_of_CcontC Hcont _ _), seg_reverse]
  rw [hrev] at G1
  linear_combination G1 + G2

/-- `rect_cauchy` without the redundant hypothesis `CcontC h`. -/
theorem rect_cauchy_of_differentiable {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (P0 P1 P2 P3 : ℂ) :
    seg_int h P0 P1 + (seg_int h P1 P2 + (seg_int h P2 P3 + seg_int h P3 P0)) = 0 :=
  rect_cauchy h (CcontC_of_continuous hh.continuous) (fun z => ⟨_, (hh z).hasDerivAt⟩) _ _ _ _

/-- For the axis-parallel rectangle with corners `z`, `w` and a continuous `h`, the Rocq
boundary sum is mathlib's rectangle-boundary expression. -/
theorem rect_seg_int_eq_boundary {h : ℂ → ℂ} (hc : Continuous h) (z w : ℂ) :
    seg_int h ⟨z.re, z.im⟩ ⟨w.re, z.im⟩ + (seg_int h ⟨w.re, z.im⟩ ⟨w.re, w.im⟩
      + (seg_int h ⟨w.re, w.im⟩ ⟨z.re, w.im⟩ + seg_int h ⟨z.re, w.im⟩ ⟨z.re, z.im⟩))
    = (∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I))
      + I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I))
      - I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I)) := by
  have hs : ∀ a b : ℂ, Continuous fun u => h (seg a b u) := fun a b =>
    hc.comp (by unfold seg; fun_prop)
  simp only [seg_int]
  rw [RectWinding.hseg_eq_integral h _ _ _ (hs _ _), RectWinding.vseg_eq_integral h _ _ _ (hs _ _),
    RectWinding.hseg_eq_integral h _ _ _ (hs _ _), RectWinding.vseg_eq_integral h _ _ _ (hs _ _),
    intervalIntegral.integral_symm z.re w.re, intervalIntegral.integral_symm z.im w.im]
  simp only [smul_neg]
  ring

/-- `rect_cauchy` at a rectangle gives mathlib's Cauchy–Goursat equation for entire `h`
(derived from the Rocq statement through `rect_seg_int_eq_boundary`). -/
theorem rect_cauchy_boundary {h : ℂ → ℂ} (hh : Differentiable ℂ h) (z w : ℂ) :
    (∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I))
      + I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I))
      - I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I)) = 0 := by
  rw [← rect_seg_int_eq_boundary hh.continuous]
  exact rect_cauchy_of_differentiable hh _ _ _ _

/-- The same equation is mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
(which needs `h` differentiable only on the closed rectangle). -/
theorem rect_cauchy_eq_mathlib {h : ℂ → ℂ} (z w : ℂ)
    (hh : DifferentiableOn ℂ h ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    (∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I))
      + I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I))
      - I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I)) = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn h z w hh

/-- Non-vacuity: `h = id` on the unit square. -/
theorem rect_cauchy_example :
    seg_int id 0 1 + (seg_int id 1 (1 + I) + (seg_int id (1 + I) I + seg_int id I 0)) = 0 :=
  rect_cauchy_of_differentiable differentiable_id _ _ _ _

end TDLean.Spectral.CauchyRectangle
