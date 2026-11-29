import Mathlib.Geometry.Manifold.PoincareConjecture

/-!
# The Poincaré conjecture (solved)

The Clay statement (J. Milnor, *The Poincaré conjecture*): every closed simply connected
3-manifold is homeomorphic to the 3-sphere. Proved by G. Perelman (2002–2003); the prize was
awarded in 2010. Not formalised anywhere.

mathlib states it in `Mathlib/Geometry/Manifold/PoincareConjecture.lean`, but as `proof_wanted`,
which produces no `Prop` one can refer to. `Poincare3` is the same statement as a definition:
a Hausdorff, compact, simply connected space locally homeomorphic to `ℝ³` (charts in `ℝ³`,
hence no boundary) is homeomorphic to the unit sphere of `ℝ⁴`. Second countability is not
assumed: a compact manifold has it.

Stated for spaces in `Type` (universe 0); every 3-manifold has a model there.
-/

namespace TDLean.Millennium

open Metric (sphere)

/-- **The Poincaré conjecture** (Perelman's theorem), topological form. -/
def Poincare3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] [CompactSpace M],
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

end TDLean.Millennium
