/-
  TDLean.Audit.ComplexityWave1 -- axiom guards for: Complexity -- wave 1 (complexity-sat/).

  Part of the roll-call registered in TDLean.lean (see TDLean/Audit.lean's header); a separate
  module so that adding it does not re-elaborate the existing guards. Every headline sits at tier
  L1 or below (`[propext, Classical.choice, Quot.sound]` or a subset); none uses `sorryAx`.
-/
import TDLean.Complexity.ThreeSAT
import TDLean.Complexity.ConcreteTM
import TDLean.Complexity.TriadicCost
import TDLean.Complexity.Liftoff

/-! ### Complexity -- wave 1 (complexity-sat/)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Complexity.ThreeSAT.inst6_UNSAT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.inst6_UNSAT

/-- info: 'TDLean.Complexity.ThreeSAT.inst6_conflictFree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.inst6_conflictFree

/-- info: 'TDLean.Complexity.ThreeSAT.construct_satisfies_first_lit_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.construct_satisfies_first_lit_false

/-- info: 'TDLean.Complexity.ThreeSAT.inverse_construction_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.inverse_construction_false

/-- info: 'TDLean.Complexity.ThreeSAT.conflictFree_sat_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.conflictFree_sat_false

/-- info: 'TDLean.Complexity.ThreeSAT.construct_incomplete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.construct_incomplete

/-- info: 'TDLean.Complexity.ThreeSAT.extractPolarity_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.extractPolarity_eq

/-- info: 'TDLean.Complexity.ThreeSAT.constructAsgn_getElem?' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.constructAsgn_getElem?

/-- info: 'TDLean.Complexity.ThreeSAT.construct_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.construct_pure

/-- info: 'TDLean.Complexity.ThreeSAT.score_permutation_same_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.score_permutation_same_false

/-- info: 'TDLean.Complexity.ThreeSAT.score_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.score_perm

/-- info: 'TDLean.Complexity.ThreeSAT.allSigns3_unsat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.allSigns3_unsat

/-- info: 'TDLean.Complexity.ThreeSAT.formula_with_distinct_vars_is_sat_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.formula_with_distinct_vars_is_sat_false

/-- info: 'TDLean.Complexity.ThreeSAT.clauseSatisfiable_wrong' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.clauseSatisfiable_wrong

/-- info: 'TDLean.Complexity.ThreeSAT.clause_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.clause_sat

/-- info: 'TDLean.Complexity.ThreeSAT.xor_self_inverse_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.xor_self_inverse_false

/-- info: 'TDLean.Complexity.ThreeSAT.residual_recovers_output_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.residual_recovers_output_false

/-- info: 'TDLean.Complexity.ThreeSAT.xor_self_inverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.xor_self_inverse

/-- info: 'TDLean.Complexity.ThreeSAT.clause_card_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.clause_card_seven

/-- info: 'TDLean.Complexity.ThreeSAT.fano_not_two_colourable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.fano_not_two_colourable

/-- info: 'TDLean.Complexity.ThreeSAT.morph_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.morph_shape

/-- info: 'TDLean.Complexity.ThreeSAT.compose_morph_inconsistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ThreeSAT.compose_morph_inconsistent

/-- info: 'TDLean.Complexity.ConcreteTM.cin_P_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.cin_P_all

/-- info: 'TDLean.Complexity.ConcreteTM.cin_NP_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.cin_NP_all

/-- info: 'TDLean.Complexity.ConcreteTM.cP_ne_NP_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.cP_ne_NP_false

/-- info: 'TDLean.Complexity.ConcreteTM.oracle_run_scan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.oracle_run_scan

/-- info: 'TDLean.Complexity.ConcreteTM.oracle_run_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.oracle_run_end

/-- info: 'TDLean.Complexity.ConcreteTM.evalPoly_one_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.evalPoly_one_one

/-- info: 'TDLean.Complexity.ConcreteTM.cin_P_all_honest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConcreteTM.cin_P_all_honest

/-- info: 'TDLean.Complexity.TriadicComplexity.op_native_cost_is_constant_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.op_native_cost_is_constant_false

/-- info: 'TDLean.Complexity.TriadicComplexity.op_native_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.op_native_cost

/-- info: 'TDLean.Complexity.TriadicComplexity.dominantPhase_A' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.dominantPhase_A

/-- info: 'TDLean.Complexity.TriadicComplexity.dominantPhase_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.dominantPhase_B

/-- info: 'TDLean.Complexity.TriadicComplexity.algo_A_is_I_phase_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.algo_A_is_I_phase_false

/-- info: 'TDLean.Complexity.TriadicComplexity.algo_B_is_N_phase_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.TriadicComplexity.algo_B_is_N_phase_false

/-- info: 'TDLean.Complexity.Liftoff.baseFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.baseFactor_zero

/-- info: 'TDLean.Complexity.Liftoff.baseFactor_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.baseFactor_continuous

/-- info: 'TDLean.Complexity.Liftoff.baseFactor_25_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.baseFactor_25_lt

/-- info: 'TDLean.Complexity.Liftoff.base_factor_large_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.base_factor_large_lt_half

/-- info: 'TDLean.Complexity.Liftoff.baseFactor_two_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.baseFactor_two_gt

/-- info: 'TDLean.Complexity.Liftoff.liftoff_constant_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.liftoff_constant_exists

/-- info: 'TDLean.Complexity.Liftoff.geom_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.geom_decay

/-- info: 'TDLean.Complexity.Liftoff.geometric_complexity_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.Liftoff.geometric_complexity_constant
