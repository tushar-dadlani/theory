/-
  TDLean.Audit.DynamicsMatching -- axiom guards for the first Dynamics / Algorithms content:
  the discrete-dynamics kit `TDLean.Dynamics.Iterate` and the verified stable-matching engine
  `TDLean.Algorithms.Matching.*` (Gale–Shapley deferred acceptance), and one kernel-checked
  stability certificate from `TDLean.Simulations.Matching`.

  Every headline theorem is within `[propext]` (several use no axioms at all); none uses
  `Quot.sound` or `Classical.choice`, and the import closure is Lean core only (no Mathlib).
-/
import TDLean.Dynamics.Iterate
import TDLean.Algorithms.Matching.Basic
import TDLean.Algorithms.Matching.GaleShapley
import TDLean.Algorithms.Matching.Input
import TDLean.Algorithms.Matching.StrategyProof
import TDLean.Simulations.Matching

/-! ## Dynamics: iterates, invariants, termination by a measure -/

/-- info: 'TDLean.Dynamics.iter_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.iter_invariant

/-- info: 'TDLean.Dynamics.orbit_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.orbit_invariant

/-- info: 'TDLean.Dynamics.iter_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.iter_inj

/-- info: 'TDLean.Dynamics.run_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.run_invariant

/-- info: 'TDLean.Dynamics.run_terminal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.run_terminal

/-- info: 'TDLean.Dynamics.steps_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.steps_le

/-- info: 'TDLean.Dynamics.run_fuel_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.run_fuel_stable

/-- info: 'TDLean.Dynamics.run_eq_iter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dynamics.run_eq_iter


/-! ## Matching basics: finite search, pigeonhole, the stability checker -/

/-- info: 'TDLean.Algorithms.Matching.findFin_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.findFin_none

/-- info: 'TDLean.Algorithms.Matching.nat_pigeonhole' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.nat_pigeonhole

/-- info: 'TDLean.Algorithms.Matching.fin_inj_surj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.fin_inj_surj

/-- info: 'TDLean.Algorithms.Matching.isStable_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.isStable_iff

/-- info: 'TDLean.Algorithms.Matching.stable_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.stable_swap

/-- info: 'TDLean.Algorithms.Matching.checkMatching_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.checkMatching_sound

/-- info: 'TDLean.Algorithms.Matching.checkMatching_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.checkMatching_complete

/-- info: 'TDLean.Algorithms.Matching.checkList_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.checkList_sound

/-- info: 'TDLean.Algorithms.Matching.checkLists_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.checkLists_sound

/-- info: 'TDLean.Algorithms.Matching.blockingPairs_nil_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.blockingPairs_nil_iff


/-! ## Deferred acceptance: termination, perfect matching, stability, optimality -/

/-- info: 'TDLean.Algorithms.Matching.terminates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.terminates

/-- info: 'TDLean.Algorithms.Matching.proposals_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.proposals_le

/-- info: 'TDLean.Algorithms.Matching.galeShapley_holds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapley_holds

/-- info: 'TDLean.Algorithms.Matching.galeShapley_bijective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapley_bijective

/-- info: 'TDLean.Algorithms.Matching.galeShapley_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapley_stable

/-- info: 'TDLean.Algorithms.Matching.isStable_galeShapley' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.isStable_galeShapley

/-- info: 'TDLean.Algorithms.Matching.galeShapley_proposer_optimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapley_proposer_optimal

/-- info: 'TDLean.Algorithms.Matching.galeShapleyRecv_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapleyRecv_stable

/-- info: 'TDLean.Algorithms.Matching.galeShapleyRecv_receiver_optimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapleyRecv_receiver_optimal


/-! ## Strategy-proofness for proposers (Dubins–Freedman) -/

/-- info: 'TDLean.Algorithms.Matching.orbit_back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.orbit_back

/-- info: 'TDLean.Algorithms.Matching.blocking_lemma' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.blocking_lemma

/-- info: 'TDLean.Algorithms.Matching.galeShapley_strategyproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Algorithms.Matching.galeShapley_strategyproof

/-! ## Simulations: a kernel-checked certificate -/

/-- info: 'TDLean.Simulations.Matching.school_result_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Simulations.Matching.school_result_stable
