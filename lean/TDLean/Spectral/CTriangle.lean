/-
  TDLean.Spectral.CTriangle

  ORACLE: spectral-theory/CTriangle.v

  What the Rocq file proves. One result, `tri_bisect` (Goursat's bisection identity): for
  `f` with `CcontC f`, the triangle boundary integral
  `tri_int f v0 v1 v2 = seg_int v0 v1 + seg_int v1 v2 + seg_int v2 v0` equals the sum of the
  boundary integrals of the four medial sub-triangles (corners and edge midpoints
  `mid a b = (a + b)/2`).

  mathlib identification. Each edge is an interval integral
  `∫ u in 0..1, f (seg a b u) * (b - a)` (`CSegInt.seg_int_eq`), i.e. the repo's
  `TDLean.Newman.chordIntegral f a b` up to commuting the product. `tri_int` below is
  stated with these integrals; `tri_int_eq_seg_int` is the bridge to the Coq
  `seg_int`-based definition. The proof is `CSegInt.seg_concat` on the three outer edges and
  `CSegInt.seg_reverse` on the three medial edges (`intervalIntegral` additivity and
  reflection), then `ring`.

  Findings. Correct as stated. The hypothesis can be weakened: only continuity of `f` along
  the three outer edges is used (`tri_bisect`); `seg_reverse` needs no hypothesis at all.
  The Coq form with `CcontC f` is `tri_bisect_CcontC`. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CSegInt

namespace TDLean.Spectral.CTriangle

open TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt

/-- The directed edge integral `∫₀¹ f (seg a b u) (b - a) du`. -/
noncomputable def edge (f : ℂ → ℂ) (a b : ℂ) : ℂ := ∫ u in (0 : ℝ)..1, f (seg a b u) * (b - a)

/-- ORACLE: spectral-theory/CTriangle.v : tri_int. The boundary integral of the triangle
    `v0 → v1 → v2 → v0`, over mathlib interval integrals. -/
noncomputable def tri_int (f : ℂ → ℂ) (v0 v1 v2 : ℂ) : ℂ :=
  edge f v0 v1 + (edge f v1 v2 + edge f v2 v0)

/-- Bridge: with `f` continuous along the three edges, `tri_int` is the Coq sum of
    `seg_int`s. -/
theorem tri_int_eq_seg_int (f : ℂ → ℂ) (v0 v1 v2 : ℂ)
    (h01 : Continuous fun u => f (seg v0 v1 u)) (h12 : Continuous fun u => f (seg v1 v2 u))
    (h20 : Continuous fun u => f (seg v2 v0 u)) :
    tri_int f v0 v1 v2 = seg_int f v0 v1 + (seg_int f v1 v2 + seg_int f v2 v0) := by
  rw [tri_int, edge, edge, edge, seg_int_eq h01, seg_int_eq h12, seg_int_eq h20]

/-- ORACLE: spectral-theory/CTriangle.v : tri_bisect.
    Goursat's bisection identity. Hypothesis (weaker than Coq's `CcontC f`): `f` continuous
    along the three outer edges. -/
theorem tri_bisect (f : ℂ → ℂ) (v0 v1 v2 : ℂ)
    (h01 : Continuous fun u => f (seg v0 v1 u)) (h12 : Continuous fun u => f (seg v1 v2 u))
    (h20 : Continuous fun u => f (seg v2 v0 u)) :
    tri_int f v0 v1 v2 =
      tri_int f v0 (mid v0 v1) (mid v2 v0) +
        (tri_int f (mid v0 v1) v1 (mid v1 v2) +
          (tri_int f (mid v2 v0) (mid v1 v2) v2 +
            tri_int f (mid v0 v1) (mid v1 v2) (mid v2 v0))) := by
  simp only [tri_int, edge]
  rw [seg_concat f v0 v1 h01, seg_concat f v1 v2 h12, seg_concat f v2 v0 h20,
    seg_reverse f (mid v0 v1) (mid v2 v0), seg_reverse f (mid v1 v2) (mid v0 v1),
    seg_reverse f (mid v2 v0) (mid v1 v2)]
  ring

/-- `tri_bisect` under the Coq hypothesis `CcontC f`. -/
theorem tri_bisect_CcontC (f : ℂ → ℂ) (hf : CcontC f) (v0 v1 v2 : ℂ) :
    tri_int f v0 v1 v2 =
      tri_int f v0 (mid v0 v1) (mid v2 v0) +
        (tri_int f (mid v0 v1) v1 (mid v1 v2) +
          (tri_int f (mid v2 v0) (mid v1 v2) v2 +
            tri_int f (mid v0 v1) (mid v1 v2) (mid v2 v0))) :=
  tri_bisect f v0 v1 v2 (continuous_seg_of_CcontC hf _ _) (continuous_seg_of_CcontC hf _ _)
    (continuous_seg_of_CcontC hf _ _)

end TDLean.Spectral.CTriangle
