/-
  TDLean.Spectral.CGoursatFTC

  ORACLE: spectral-theory/CGoursatFTC.v

  What the Rocq file proves. The components of the straight segment
  `seg a b s = a + s (b - a)` have derivatives `Re (b - a)`, `Im (b - a)` (`dseg_Re`,
  `dseg_Im`); the segment FTC `seg_int f a b = H b - H a` when `H' = f` on all of `ℂ`
  (`seg_FTC`); and, telescoping over the three edges, the triangle boundary integral of a
  function with a global primitive is `0` (`tri_int_primitive_zero`).

  mathlib identification. Edges and triangles are `CTriangle.edge` / `CTriangle.tri_int`
  (mathlib interval integrals `∫ u in 0..1, f (seg a b u) * (b - a)`; bridge to the Coq
  `seg_int` is `CSegInt.seg_int_eq`, `CTriangle.tri_int_eq_seg_int`). The FTC is
  `CPathFTC.pathint_FTC` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`); `edge` is the
  repository's `TDLean.Newman.chordIntegral` (`edge_eq_chordIntegral`), whose FTC is
  `Newman.chordIntegral_eq_sub`.

  Findings.
  * The Coq hypothesis `CcontC f` is redundant: if `HasDerivAt H (f z) z` for every `z`,
    then `H` is entire, `f = deriv H`, and `deriv H` is entire
    (`DifferentiableOn.deriv`), hence continuous. `seg_FTC` and `tri_int_primitive_zero`
    are proved without it; `seg_FTC_coq` restates `seg_FTC` for the Coq `seg_int`.
  * Goursat for entire functions follows from the repository's radial primitive
    (`TDLean.Newman.hasDerivAt_radialPrimitive`, with `U = univ`): `tri_int f = 0` for every
    differentiable `f : ℂ → ℂ` (`tri_int_eq_zero_of_differentiable`). This is the statement
    the Goursat bricks (`CGoursatLin`, `CGoursatML`, this file) are building toward.
  No `Admitted` in the Rocq file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTriangle
import TDLean.Spectral.CPathFTC
import TDLean.Newman.StarPrimitive

namespace TDLean.Spectral.CGoursatFTC

open TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle

/-- ORACLE: spectral-theory/CGoursatFTC.v : dseg_Re. -/
theorem dseg_Re (a b : ℂ) (s0 : ℝ) :
    HasDerivAt (fun s => (seg a b s).re) (seg' a b s0).re s0 :=
  ((CPathFTC.hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_seg a b s0)).1

/-- ORACLE: spectral-theory/CGoursatFTC.v : dseg_Im. -/
theorem dseg_Im (a b : ℂ) (s0 : ℝ) :
    HasDerivAt (fun s => (seg a b s).im) (seg' a b s0).im s0 :=
  ((CPathFTC.hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_seg a b s0)).2

/-- A function that is everywhere the complex derivative of some `H` is continuous
    (it is `deriv H`, and `H` is entire). -/
theorem continuous_of_primitive {H f : ℂ → ℂ} (hH : ∀ z, HasDerivAt H (f z) z) :
    Continuous f := by
  have hd : Differentiable ℂ H := fun z => (hH z).differentiableAt
  have hf : f = deriv H := funext fun z => (hH z).deriv.symm
  rw [hf]
  have := (hd.differentiableOn (s := Set.univ)).deriv isOpen_univ
  exact (differentiableOn_univ.1 this).continuous

/-- ORACLE: spectral-theory/CGoursatFTC.v : seg_FTC.
    No continuity hypothesis on `f` is needed (Coq: `CcontC f`). -/
theorem seg_FTC (H f : ℂ → ℂ) (a b : ℂ) (hH : ∀ z, HasDerivAt H (f z) z) :
    edge f a b = H b - H a := by
  have hc : Continuous fun u => f (seg a b u) * seg' a b u :=
    ((continuous_of_primitive hH).comp (Ccont_seg a b)).mul (Ccont_seg' a b)
  have := CPathFTC.pathint_FTC H f (seg a b) (seg' a b) hc 0 1 zero_le_one
    (fun s _ _ => hH _) (fun s _ _ => dseg_Re a b s) (fun s _ _ => dseg_Im a b s)
  rw [seg_1, seg_0] at this
  exact this

/-- `seg_FTC` for the Coq `seg_int` (Coq hypotheses, `CcontC f` included). -/
theorem seg_FTC_coq (H f : ℂ → ℂ) (_hf : CcontC f) (a b : ℂ)
    (hH : ∀ z, HasDerivAt H (f z) z) : seg_int f a b = H b - H a := by
  rw [seg_int_eq ((continuous_of_primitive hH).comp (Ccont_seg a b))]
  exact seg_FTC H f a b hH

/-- `edge` is the repository's `Newman.chordIntegral`. -/
theorem edge_eq_chordIntegral (f : ℂ → ℂ) (a b : ℂ) :
    edge f a b = TDLean.Newman.chordIntegral f a b := by
  simp only [edge, TDLean.Newman.chordIntegral, seg_eq_chord, mul_comm]

/-- ORACLE: spectral-theory/CGoursatFTC.v : tri_int_primitive_zero.
    No continuity hypothesis on `f` is needed (Coq: `CcontC f`). -/
theorem tri_int_primitive_zero (H f : ℂ → ℂ) (v0 v1 v2 : ℂ)
    (hH : ∀ z, HasDerivAt H (f z) z) : tri_int f v0 v1 v2 = 0 := by
  rw [tri_int, seg_FTC H f v0 v1 hH, seg_FTC H f v1 v2 hH, seg_FTC H f v2 v0 hH]
  ring

/-- Goursat's theorem for entire functions: every triangle boundary integral vanishes.
    The primitive is the repository's radial primitive (`Newman.StarPrimitive`). -/
theorem tri_int_eq_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (v0 v1 v2 : ℂ) : tri_int f v0 v1 v2 = 0 :=
  tri_int_primitive_zero (TDLean.Newman.radialPrimitive f) f v0 v1 v2 fun z =>
    TDLean.Newman.hasDerivAt_radialPrimitive isOpen_univ
      (fun _ _ _ _ => Set.mem_univ _) hf.differentiableOn (Set.mem_univ z)

/-- Non-vacuity: `f = 1` (primitive `id`) on the triangle `0, 1, i`. The single edge
    `0 → 1` is `1`, while the closed triangle gives `0`. -/
theorem tri_int_primitive_zero_example :
    edge (fun _ => 1) 0 1 = 1 ∧ tri_int (fun _ => 1) 0 1 Complex.I = 0 :=
  ⟨by rw [seg_FTC id _ 0 1 fun z => hasDerivAt_id z]; simp,
    tri_int_primitive_zero id _ 0 1 Complex.I fun z => hasDerivAt_id z⟩

end TDLean.Spectral.CGoursatFTC
