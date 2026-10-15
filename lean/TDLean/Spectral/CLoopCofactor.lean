/-
  TDLean.Spectral.CLoopCofactor

  ORACLE: spectral-theory/CLoopCofactor.v

  What the Rocq file proves.
  * `rect_loop_region`: for `U` convex and open, `h` globally `CcontC` and complex-
    differentiable at every point of `U`, and four corners `P0, …, P3 ∈ U`, the sum of the four
    `pathint`s of `h` along the edges `P0 → P1 → P2 → P3 → P0` is `0`
    (`ExplicitFormulaRegionResidue.rect_cauchy_region` plus `seg_int = pathint`);
  * `rect_loop_axis`: the same for the axis-parallel rectangle with corners
    `x1 + iy0, x1 + iy1, x0 + iy1, x0 + iy0`;
  * `cofactor_logderiv_holo`: if `G' = Gd` on `U`, `Gd` is differentiable on `U` and `G ≠ 0`
    on `U`, then `Gd / G` is complex-differentiable at every point of `U`.

  Transcription. `Convex`/`Open` are `CPrimConv`'s (`Convex_iff`, `Open_iff`: mathlib's
  `Convex ℝ`, `IsOpen`); `is_Cderiv` is `HasDerivAt`; `Cmul (Gd u) (Cinv (G u))` is
  `Gd u * (G u)⁻¹`; `mkC x y` is `⟨x, y⟩`. Lean's `pathint` takes no continuity witness, so
  Rocq's `Hf1`–`Hf4` are dropped (the statements are stronger).

  mathlib identifications (beyond Rocq). `rect_loop_region_mathlib`: the same over
  `Convex ℝ U`, `IsOpen U`, `Continuous h`, `DifferentiableOn ℂ h U`.
  `logDeriv_differentiableOn`: for `G` differentiable on an open `U` and zero-free there,
  mathlib's `logDeriv G = deriv G / G` is differentiable on `U` (the hypothesis on `Gd` in
  `cofactor_logderiv_holo` is automatic: derivatives of holomorphic functions are holomorphic).

  Findings. All true and not vacuous. `rect_loop_axis` is a direct instance of
  `rect_loop_region`. `Open U` is unused (`rect_cauchy_region'`: Goursat on a convex set). The
  header's narrative ("the cofactor contributes nothing", the argument principle) is not a
  statement here: no zero-peeling `F = prodfac l · G`, no clamp of `G'/G` to a global `CcontC`
  function, and no link between `cofactor_logderiv_holo` and `rect_loop_region` is proved.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ExplicitFormulaRegionResidue
import TDLean.Spectral.CHoloCalculus

namespace TDLean.Spectral.CLoopCofactor

open Complex TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv

/-- ORACLE: spectral-theory/CLoopCofactor.v : rect_loop_region.
The loop integral of `h` round a quadrilateral with corners in a convex open `U`, on which `h`
is holomorphic (`h` globally `CcontC`), vanishes. -/
theorem rect_loop_region (U : ℂ → Prop) (HU : Convex U) (HO : Open U) (h : ℂ → ℂ)
    (Hcont : CcontC h) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (P0 P1 P2 P3 : ℂ)
    (H0 : U P0) (H1 : U P1) (H2 : U P2) (H3 : U P3) :
    pathint (seg P0 P1) (seg' P0 P1) h 0 1 + (pathint (seg P1 P2) (seg' P1 P2) h 0 1 +
      (pathint (seg P2 P3) (seg' P2 P3) h 0 1 + pathint (seg P3 P0) (seg' P3 P0) h 0 1)) =
      0 :=
  ExplicitFormulaRegionResidue.rect_cauchy_region U HU HO h Hcont Hhol P0 P1 P2 P3 H0 H1 H2 H3

/-- ORACLE: spectral-theory/CLoopCofactor.v : rect_loop_axis.
The axis-parallel rectangle `x1+iy0 → x1+iy1 → x0+iy1 → x0+iy0 → x1+iy0` instance. -/
theorem rect_loop_axis (U : ℂ → Prop) (HU : Convex U) (HO : Open U) (h : ℂ → ℂ)
    (Hcont : CcontC h) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (x0 x1 y0 y1 : ℝ)
    (H0 : U ⟨x1, y0⟩) (H1 : U ⟨x1, y1⟩) (H2 : U ⟨x0, y1⟩) (H3 : U ⟨x0, y0⟩) :
    pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) h 0 1 +
      (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) h 0 1 +
      (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) h 0 1 +
        pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) h 0 1)) = 0 :=
  rect_loop_region U HU HO h Hcont Hhol _ _ _ _ H0 H1 H2 H3

/-- ORACLE: spectral-theory/CLoopCofactor.v : cofactor_logderiv_holo.
If `G' = Gd` on `U`, `Gd` is differentiable on `U` and `G` is zero-free on `U`, then
`Gd / G` is complex-differentiable at each point of `U`. -/
theorem cofactor_logderiv_holo (U : ℂ → Prop) (G Gd : ℂ → ℂ)
    (HGd : ∀ z, U z → HasDerivAt G (Gd z) z) (HGdd : ∀ z, U z → ∃ d, HasDerivAt Gd d z)
    (HGne : ∀ z, U z → G z ≠ 0) :
    ∀ z, U z → ∃ d, HasDerivAt (fun u => Gd u * (G u)⁻¹) d z := by
  intro z hz
  obtain ⟨d2, hd2⟩ := HGdd z hz
  exact ⟨_, CHoloCalculus.Cderiv_div hd2 (HGd z hz) (HGne z hz)⟩

/-- Beyond Rocq: `rect_loop_region` over mathlib's `Convex ℝ`, `IsOpen`, `Continuous`,
`DifferentiableOn`. -/
theorem rect_loop_region_mathlib {U : Set ℂ} (HU : _root_.Convex ℝ U) (HO : IsOpen U)
    {h : ℂ → ℂ} (Hcont : Continuous h) (Hhol : DifferentiableOn ℂ h U) {P0 P1 P2 P3 : ℂ}
    (H0 : P0 ∈ U) (H1 : P1 ∈ U) (H2 : P2 ∈ U) (H3 : P3 ∈ U) :
    pathint (seg P0 P1) (seg' P0 P1) h 0 1 + (pathint (seg P1 P2) (seg' P1 P2) h 0 1 +
      (pathint (seg P2 P3) (seg' P2 P3) h 0 1 + pathint (seg P3 P0) (seg' P3 P0) h 0 1)) =
      0 :=
  rect_loop_region (· ∈ U) ((Convex_iff U).2 HU) ((Open_iff U).2 HO) h
    (CcontC_of_continuous Hcont)
    (fun z hz => ⟨_, ((Hhol z hz).differentiableAt (HO.mem_nhds hz)).hasDerivAt⟩)
    P0 P1 P2 P3 H0 H1 H2 H3

/-- Beyond Rocq: for `G` holomorphic and zero-free on an open `U`, mathlib's logarithmic
derivative `logDeriv G = G'/G` is holomorphic on `U`. -/
theorem logDeriv_differentiableOn {U : Set ℂ} (HO : IsOpen U) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hne : ∀ z ∈ U, G z ≠ 0) :
    DifferentiableOn ℂ (logDeriv G) U := by
  have hd : DifferentiableOn ℂ (deriv G) U := hG.deriv HO
  have : logDeriv G = fun z => deriv G z / G z := rfl
  rw [this]
  exact hd.div hG hne

end TDLean.Spectral.CLoopCofactor
