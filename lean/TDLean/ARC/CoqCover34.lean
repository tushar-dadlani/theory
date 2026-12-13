/-
  TDLean.ARC.CoqCover34 -- the unnamed results of `arc-agi/ARC2_SolverSoundness.v` and
  `arc-agi/ARC2_IntegratedSolver.v`, on the objects of `TDLean.ARC.Soundness` and
  `TDLean.ARC.Integrated`.

  Honest summary. Everything here is definitional bookkeeping: list-indexed consistency,
  Boolean equality reflecting into `=`, `consensus_transform` reading off the FIRST demo only
  (the others are ignored), the triadic "phase" being a three-valued tag, and the solver
  state's output field being the solver. The real content of both files is in
  `Soundness.identifiable_generalizes` and the refutation
  `Soundness.ground_truth_generalization_false`.
-/
import TDLean.ARC.Soundness
import TDLean.ARC.Integrated

namespace TDLean.ARC.CoqCover34

open TDLean.ARC

/-! ## `ARC2_SolverSoundness.v` -/

namespace SolverSoundness

open TDLean.ARC.Soundness

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : demos_consistent -/
def DemosConsistent (t : Transform) : List (Grid × Grid) → Prop
  | [] => True
  | d :: rest => DemoConsistent t d ∧ DemosConsistent t rest

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : consensus_transform -/
def consensusTransform : List Grid → List Grid → Option Transform
  | gi :: _, go :: _ => some (familyToTransform (detect gi go))
  | _, _ => none

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : demos_consistent_empty demos_consistent_cons identity_consistent_self -/
theorem demos_consistent_facts (t : Transform) (d : Grid × Grid) (rest : List (Grid × Grid))
    (g : Grid) :
    DemosConsistent t [] ∧
    (DemoConsistent t d → DemosConsistent t rest → DemosConsistent t (d :: rest)) ∧
    DemoConsistent .identity (g, g) :=
  ⟨trivial, fun h1 h2 => ⟨h1, h2⟩, rfl⟩

/-- Boolean equalities reflect into `=`.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : grid_eqb_true_eq family_eqb_true_eq -/
theorem eqb_true_eq :
    (∀ g1 g2 : Grid, gridEqb g1 g2 = true → g1 = g2) ∧
    (∀ f1 f2 : Family, decide (f1 = f2) = true → f1 = f2) :=
  ⟨fun g1 g2 h => (gridEqb_iff g1 g2).1 h, fun _ _ h => of_decide_eq_true h⟩

/-- The consensus reads the first demo only.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : consensus_picks_family family_to_transform_preserve -/
theorem consensus_picks_family (g1 g1' : Grid) (ri ro : List Grid) :
    consensusTransform (g1 :: ri) (g1' :: ro) = some (familyToTransform (detect g1 g1')) ∧
    familyToTransform .preserve = .identity := ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : solver_demo_recovery_implies_consistency -/
theorem solver_demo_recovery_implies_consistency (d : Grid × Grid)
    (h : eval (demoToTransform d) d.1 = d.2) : DemoConsistent (demoToTransform d) d := h

end SolverSoundness

/-! ## `ARC2_IntegratedSolver.v` -/

namespace IntegratedSolver

open TDLean.ARC.Integrated

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : transform_phase -/
def transformPhase : Transform → Sym3
  | .identity => .I
  | .recolor _ _ => .F
  | _ => .N

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : SolverState -/
structure SolverState where
  demos : List (Grid × Grid)
  test : Grid
  fProj : List Nat
  nDims : Nat × Nat
  iMatch : Option Grid
  transform : Transform
  output : Grid

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : build_state -/
def buildState (ds : List (Grid × Grid)) (test : Grid) : SolverState :=
  let m := demoLookup ds test
  ⟨ds, test, test.flatten, (gridRows test, gridCols test), m, multiDemoToTransform ds,
    match m with
    | some go => go
    | none => eval (multiDemoToTransform ds) test⟩

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : empty_demos_identity transform_phase_total self_demo_I_phase state_output_matches_solver -/
theorem integrated_facts (t : Transform) (g : Grid) (ds : List (Grid × Grid)) (test : Grid) :
    multiDemoToTransform [] = .identity ∧
    (transformPhase t = .I ∨ transformPhase t = .N ∨ transformPhase t = .F) ∧
    transformPhase (demoToTransform g g) = .I ∧
    (buildState ds test).output = kleisliSolver ds test := by
  refine ⟨rfl, ?_, by rw [demoToTransform_self]; rfl, rfl⟩
  cases h : transformPhase t
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : two_demo_eval -/
theorem two_demo_eval (p q : Grid × Grid) :
    eval (multiDemoToTransform [p, q]) =
      eval (demoToTransform p.1 p.2) ∘ eval (demoToTransform q.1 q.2) := rfl

/-- The master conjunction, minus its vacuous first clause (`∃ g, kleisli_solver demos test =
  g`), assembled from `TDLean.ARC.Integrated`. True, but note what it says: on a demo input
  the solver returns the demo output, and otherwise it applies the COMPOSITE of all per-demo
  transforms, so two `flip_h` demos cancel (`Integrated.composition_generalization_false`).
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : INTEGRATED_SOLVER_OK -/
theorem integrated_solver_ok :
    (∀ (p : Grid × Grid) rest, kleisliSolver (p :: rest) p.1 = p.2) ∧
    (∀ test, kleisliSolver [] test = test) ∧
    (∀ ds, transformSize (multiDemoToTransform ds) ≤ 2 * ds.length + 1) ∧
    (∀ g, demoToTransform g g = .identity) ∧
    (∀ g, gridEqb g (ARC.flipH g) = false → demoToTransform g (ARC.flipH g) = .flipH) ∧
    (∀ p : Grid × Grid, multiDemoToTransform [p] = demoToTransform p.1 p.2) ∧
    (∀ p q : Grid × Grid, multiDemoToTransform [p, q] =
      .compose (demoToTransform p.1 p.2) (demoToTransform q.1 q.2)) ∧
    eval (multiDemoToTransform []) = id ∧
    (∀ p q : Grid × Grid, eval (multiDemoToTransform [p, q]) =
      eval (demoToTransform p.1 p.2) ∘ eval (demoToTransform q.1 q.2)) ∧
    (∀ t, transformPhase t = .I ∨ transformPhase t = .N ∨ transformPhase t = .F) ∧
    (∀ g, transformPhase (demoToTransform g g) = .I) ∧
    (∀ ds test, (buildState ds test).output = kleisliSolver ds test) := by
  refine ⟨solver_first_demo_recovery, solver_empty_demos, solver_AST_size_bound,
    demoToTransform_self, fun g h => demoToTransform_flipH g (fun e => ?_),
    fun _ => rfl, fun _ _ => rfl, rfl, two_demo_eval,
    fun t => (integrated_facts t [] [] []).2.1,
    fun g => (integrated_facts .identity g [] []).2.2.1,
    fun ds test => (integrated_facts .identity [] ds test).2.2.2⟩
  rw [← e, gridEqb_refl] at h
  exact Bool.noConfusion h

end IntegratedSolver

end TDLean.ARC.CoqCover34
