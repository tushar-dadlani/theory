/-
  TDLean.Spectral.CGoursatML

  ORACLE: spectral-theory/CGoursatML.v

  What the Rocq file proves. Definitions of the perimeter `perim v0 v1 v2` (sum of the three
  side lengths) and the diameter `diam v0 v1 v2` (largest side); `perim ≥ 0`
  (`perim_nonneg`); the ML estimate for one segment, `‖seg_int f a b‖ ≤ 2 M ‖b - a‖` when
  `‖f‖ ≤ M` on the segment (`seg_int_ML`), and for the triangle boundary,
  `‖tri_int f‖ ≤ 2 M · perim` (`tri_int_ML`). `diam` is defined but no result uses it.

  mathlib identification. Edges and triangles are `CTriangle.edge` / `CTriangle.tri_int`
  (interval integrals; bridge `CTriangle.tri_int_eq_seg_int`); the estimate is
  `intervalIntegral.norm_integral_le_of_norm_le_const` (as `CIntegral2.Cintf_ML_sharp`).
  On an edge it is the repository's `Newman.norm_chordIntegral_le`.

  Findings.
  * The factor `2` is an artifact of `Cintf_ML` (see `DICTIONARY.md`). Sharp:
    `‖edge f a b‖ ≤ M ‖b - a‖` (`seg_int_ML_sharp`), `‖tri_int f‖ ≤ M · perim`
    (`tri_int_ML_sharp`).
  * The hypothesis `CcontC f` is not needed for the bound (the estimate holds for the
    Lebesgue interval integral of any function); the Lean statements drop it.
    Under `CcontC f` they are statements about the Coq `seg_int` (`seg_int_ML_coq`).
  * Added: `diam ≤ perim ≤ 3 · diam` (`diam_le_perim`, `perim_le_three_diam`), which is
    how the two quantities enter a Goursat estimate.
  No `Admitted` in the Rocq file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTriangle

namespace TDLean.Spectral.CGoursatML

open TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle

/-- ORACLE: spectral-theory/CGoursatML.v : perim. -/
noncomputable def perim (v0 v1 v2 : ℂ) : ℝ := ‖v1 - v0‖ + ‖v2 - v1‖ + ‖v0 - v2‖

/-- ORACLE: spectral-theory/CGoursatML.v : diam. -/
noncomputable def diam (v0 v1 v2 : ℂ) : ℝ := max ‖v1 - v0‖ (max ‖v2 - v1‖ ‖v0 - v2‖)

/-- ORACLE: spectral-theory/CGoursatML.v : perim_nonneg. -/
theorem perim_nonneg (v0 v1 v2 : ℂ) : 0 ≤ perim v0 v1 v2 := by unfold perim; positivity

/-- The sharp segment ML bound. No continuity hypothesis. -/
theorem seg_int_ML_sharp (f : ℂ → ℂ) (a b : ℂ) (M : ℝ)
    (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg a b s)‖ ≤ M) :
    ‖edge f a b‖ ≤ M * ‖b - a‖ := by
  have h := CIntegral2.Cintf_ML_sharp (fun u => f (seg a b u) * (b - a)) 0 1
    (M * ‖b - a‖) zero_le_one fun u h0 h1 => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM u h0 h1) (norm_nonneg _)
  simpa [edge] using h

/-- ORACLE: spectral-theory/CGoursatML.v : seg_int_ML.
    (Factor `2` as in Coq; the `CcontC f` hypothesis is not needed.) -/
theorem seg_int_ML (f : ℂ → ℂ) (a b : ℂ) (M : ℝ)
    (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg a b s)‖ ≤ M) :
    ‖edge f a b‖ ≤ 2 * M * ‖b - a‖ := by
  have h := seg_int_ML_sharp f a b M hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl zero_le_one)
  nlinarith [norm_nonneg (b - a)]

/-- `seg_int_ML` for the Coq `seg_int`, under the Coq hypothesis `CcontC f`. -/
theorem seg_int_ML_coq (f : ℂ → ℂ) (hf : CcontC f) (a b : ℂ) (M : ℝ)
    (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg a b s)‖ ≤ M) :
    ‖seg_int f a b‖ ≤ 2 * M * ‖b - a‖ := by
  rw [seg_int_eq (continuous_seg_of_CcontC hf a b)]
  exact seg_int_ML f a b M hM

/-- The sharp triangle ML bound. No continuity hypothesis. -/
theorem tri_int_ML_sharp (f : ℂ → ℂ) (v0 v1 v2 : ℂ) (M : ℝ)
    (h01 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v0 v1 s)‖ ≤ M)
    (h12 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v1 v2 s)‖ ≤ M)
    (h20 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v2 v0 s)‖ ≤ M) :
    ‖tri_int f v0 v1 v2‖ ≤ M * perim v0 v1 v2 := by
  have e1 := seg_int_ML_sharp f v0 v1 M h01
  have e2 := seg_int_ML_sharp f v1 v2 M h12
  have e3 := seg_int_ML_sharp f v2 v0 M h20
  calc ‖tri_int f v0 v1 v2‖ ≤ ‖edge f v0 v1‖ + (‖edge f v1 v2‖ + ‖edge f v2 v0‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ M * perim v0 v1 v2 := by unfold perim; nlinarith

/-- ORACLE: spectral-theory/CGoursatML.v : tri_int_ML.
    (Factor `2` as in Coq; the `CcontC f` hypothesis is not needed.) -/
theorem tri_int_ML (f : ℂ → ℂ) (v0 v1 v2 : ℂ) (M : ℝ)
    (h01 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v0 v1 s)‖ ≤ M)
    (h12 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v1 v2 s)‖ ≤ M)
    (h20 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖f (seg v2 v0 s)‖ ≤ M) :
    ‖tri_int f v0 v1 v2‖ ≤ 2 * M * perim v0 v1 v2 := by
  have h := tri_int_ML_sharp f v0 v1 v2 M h01 h12 h20
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h01 0 le_rfl zero_le_one)
  nlinarith [perim_nonneg v0 v1 v2]

/-- The diameter is at most the perimeter. -/
theorem diam_le_perim (v0 v1 v2 : ℂ) : diam v0 v1 v2 ≤ perim v0 v1 v2 := by
  unfold diam perim
  have := norm_nonneg (v1 - v0); have := norm_nonneg (v2 - v1); have := norm_nonneg (v0 - v2)
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

/-- The perimeter is at most three diameters. -/
theorem perim_le_three_diam (v0 v1 v2 : ℂ) : perim v0 v1 v2 ≤ 3 * diam v0 v1 v2 := by
  unfold diam perim
  have h1 := le_max_left ‖v1 - v0‖ (max ‖v2 - v1‖ ‖v0 - v2‖)
  have h2 := le_max_left ‖v2 - v1‖ ‖v0 - v2‖
  have h3 := le_max_right ‖v2 - v1‖ ‖v0 - v2‖
  have h4 := le_max_right ‖v1 - v0‖ (max ‖v2 - v1‖ ‖v0 - v2‖)
  linarith

/-- Non-vacuity and sharpness of `seg_int_ML_sharp`: with `f = 1` the edge `0 → 1` meets
    the sharp bound `M ‖b - a‖ = 1` with equality, so the factor `2` is never needed. -/
theorem seg_int_ML_sharp_attained : ‖edge (fun _ => (1 : ℂ)) 0 1‖ = 1 * ‖(1 : ℂ) - 0‖ := by
  simp [edge]

end TDLean.Spectral.CGoursatML
