/-
  TDLean.Millennium.TriadicMetric -- `triadic_riemannian_geometry.v`: three false Admitted
  lemmas, and what the phase calculus actually is.

  ORACLE: millennium-problems/triadic_riemannian_geometry.v (TReal, treal_mul, tmetric,
          i_metric_i_phase, n_metric_i_phase, both_layers_same_metric_phase, cross_layer_via_omega)

  The file posits a type `R` with six ring-like axioms, tags reals with a phase (`TRealI r`,
  `TRealN r`, `TRealF`), and defines a "metric" on tagged tangent vectors. The six axioms are
  satisfied by ℝ, so we instantiate `R := ℝ` (a model of the Rocq context).

  **Inconsistent.** Three Admitted lemmas are false, so the file proves `False`
  (`docs/triadic_gw_conjecture.md:250` calls it "zero Admitted"):
  * `i_metric_i_phase` (`:188`): a vector *tagged* `I` may carry `F` or `N` components, and the
    tag never constrains them; with components `(I 1, I 1)` and `(N 1, N 1)` the metric has phase
    `N` (`i_metric_i_phase_false`);
  * `n_metric_i_phase` (`:195`), the same at phase `N`;
  * `cross_layer_via_omega` (`:289`): nothing ties the geodesic type to the layers of its ends;
  and `both_layers_same_metric_phase` (proved from the first two) is false as well.

  **What is true**: the phase of a product is the product of phases in `SignType`
  (`phase_mul`; `I ↦ 1`, `N ↦ −1`, `F ↦ 0`), so the honest version of the metric lemmas needs the
  component phases, not the tag: if all four components have the same phase in `{I, N}`, the
  metric has phase `I` (`metric_phase_I`).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Defs

namespace TDLean.Millennium.TriadicMetric

/-- ORACLE: triadic_riemannian_geometry.v : TVal. -/
inductive TVal | I | N | F
  deriving DecidableEq, Repr

open TVal

/-- ORACLE: triadic_riemannian_geometry.v : TReal (with `R := ℝ`). -/
inductive TReal
  | tI : ℝ → TReal
  | tN : ℝ → TReal
  | tF : TReal

open TReal

/-- ORACLE: triadic_riemannian_geometry.v : treal_phase. -/
def phase : TReal → TVal
  | tI _ => I
  | tN _ => N
  | tF => F

/-- ORACLE: triadic_riemannian_geometry.v : treal_add. -/
def tadd : TReal → TReal → TReal
  | tF, _ => tF
  | _, tF => tF
  | tI a, tI b => tI (a + b)
  | tN a, tN b => tN (a + b)
  | _, _ => tF

/-- ORACLE: triadic_riemannian_geometry.v : treal_mul. -/
def tmul : TReal → TReal → TReal
  | tF, _ => tF
  | _, tF => tF
  | tI a, tI b => tI (a * b)
  | tN a, tN b => tI (a * b)
  | tI a, tN b => tN (a * b)
  | tN a, tI b => tN (a * b)

/-- ORACLE: triadic_riemannian_geometry.v : TTangent (base point omitted: `tmetric` ignores it). -/
structure TTangent where
  vec : TReal × TReal
  tphase : TVal

/-- ORACLE: triadic_riemannian_geometry.v : tmetric, verbatim. -/
def tmetric (v w : TTangent) : TReal :=
  match v.tphase, w.tphase with
  | F, _ => tF
  | _, F => tF
  | I, N => tF
  | N, I => tF
  | I, I => tadd (tmul v.vec.1 w.vec.1) (tmul v.vec.2 w.vec.2)
  | N, N => tadd (tmul v.vec.1 w.vec.1) (tmul v.vec.2 w.vec.2)

/-- The phase as a sign. -/
def toSign : TVal → SignType
  | I => 1
  | N => -1
  | F => 0

/-- **The honest core**: the phase of a product is the product of phases (`SignType`). -/
theorem phase_mul (x y : TReal) :
    toSign (phase (tmul x y)) = toSign (phase x) * toSign (phase y) := by
  cases x <;> cases y <;> rfl

/-- ORACLE: triadic_riemannian_geometry.v : i_metric_i_phase -- Admitted there, and **false**:
  tagged `I`, components `(I 1, I 1)` and `(N 1, N 1)`; the metric is `N 2`. -/
theorem i_metric_i_phase_false :
    ¬ ∀ v w : TTangent, v.tphase = I → w.tphase = I → phase (tmetric v w) = I := by
  intro h
  have := h ⟨(tI 1, tI 1), I⟩ ⟨(tN 1, tN 1), I⟩ rfl rfl
  simp [tmetric, tmul, tadd, phase] at this

/-- ORACLE: triadic_riemannian_geometry.v : n_metric_i_phase -- Admitted there, and **false**:
  tagged `N` with `F` components gives phase `F`. -/
theorem n_metric_i_phase_false :
    ¬ ∀ v w : TTangent, v.tphase = N → w.tphase = N → phase (tmetric v w) = I := by
  intro h
  have := h ⟨(tF, tF), N⟩ ⟨(tF, tF), N⟩ rfl rfl
  simp [tmetric, tmul, tadd, phase] at this

/-- ORACLE: triadic_riemannian_geometry.v : both_layers_same_metric_phase -- "proved" there from
  the two false lemmas, and **false**. -/
theorem both_layers_same_metric_phase_false :
    ¬ ∀ v₁ v₂ w₁ w₂ : TTangent, v₁.tphase = I → v₂.tphase = I → w₁.tphase = N → w₂.tphase = N →
      phase (tmetric v₁ v₂) = phase (tmetric w₁ w₂) := by
  intro h
  have := h ⟨(tI 1, tI 1), I⟩ ⟨(tI 1, tI 1), I⟩ ⟨(tF, tF), N⟩ ⟨(tF, tF), N⟩ rfl rfl rfl rfl
  simp [tmetric, tmul, tadd, phase] at this

/-- The true version: when the four components share one phase in `{I, N}` (and the tags agree),
  the metric has phase `I`. -/
theorem metric_phase_I (t : TVal) (ht : t ≠ F) (a b c d : ℝ) :
    let mk : ℝ → TReal := if t = I then tI else tN
    phase (tmetric ⟨(mk a, mk b), t⟩ ⟨(mk c, mk d), t⟩) = I := by
  cases t <;> simp_all [tmetric, tmul, tadd, phase]

/-- ORACLE: triadic_riemannian_geometry.v : GeodesicType. -/
inductive GeodesicType | iGeo | nGeo | omegaGeo | flipGeo

/-- ORACLE: triadic_riemannian_geometry.v : ManifoldLayer. -/
inductive Layer | LI | LN | LF

/-- ORACLE: triadic_riemannian_geometry.v : TGeodesic (coordinates omitted: unconstrained). -/
structure TGeodesic where
  gtype : GeodesicType
  startLayer : Layer
  endLayer : Layer

/-- ORACLE: triadic_riemannian_geometry.v : cross_layer_via_omega -- Admitted there, and
  **false**: the record does not tie the geodesic type to the layers. -/
theorem cross_layer_via_omega_false :
    ¬ ∀ g : TGeodesic, g.startLayer = .LI → g.endLayer = .LN →
      g.gtype = .omegaGeo ∨ g.gtype = .flipGeo := by
  intro h
  rcases h ⟨.iGeo, .LI, .LN⟩ rfl rfl with h | h <;> cases h

end TDLean.Millennium.TriadicMetric
