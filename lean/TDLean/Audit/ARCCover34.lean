/-
  TDLean.Audit.ARCCover34 -- axiom guards for TDLean.ARC.CoqCover34
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover34

/-- info: 'TDLean.ARC.CoqCover34.SolverSoundness.demos_consistent_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.SolverSoundness.demos_consistent_facts

/-- info: 'TDLean.ARC.CoqCover34.SolverSoundness.eqb_true_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.SolverSoundness.eqb_true_eq

/-- info: 'TDLean.ARC.CoqCover34.SolverSoundness.consensus_picks_family' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.SolverSoundness.consensus_picks_family

/-- info: 'TDLean.ARC.CoqCover34.SolverSoundness.solver_demo_recovery_implies_consistency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.SolverSoundness.solver_demo_recovery_implies_consistency

/-- info: 'TDLean.ARC.CoqCover34.IntegratedSolver.integrated_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.IntegratedSolver.integrated_facts

/-- info: 'TDLean.ARC.CoqCover34.IntegratedSolver.two_demo_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.IntegratedSolver.two_demo_eval

/-- info: 'TDLean.ARC.CoqCover34.IntegratedSolver.integrated_solver_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover34.IntegratedSolver.integrated_solver_ok
