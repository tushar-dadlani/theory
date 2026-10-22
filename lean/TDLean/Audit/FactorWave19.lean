/-
  TDLean.Audit.FactorWave19 -- axiom guards for: Factor wave 19: stages, colimit, truncation,
  squarefree tower, primorial ladder and projective limit with no axioms
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureStage

/-! ### Factor wave 19: axiom-free stages and limits

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.inStage_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.inStage_length

/-- info: 'TDLean.Factor.Pure.inStage_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.inStage_mul

/-- info: 'TDLean.Factor.Pure.transition' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.transition

/-- info: 'TDLean.Factor.Pure.incl_transition' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.incl_transition

/-- info: 'TDLean.Factor.Pure.stageOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.stageOf

/-- info: 'TDLean.Factor.Pure.trunc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc

/-- info: 'TDLean.Factor.Pure.get_trunc_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_trunc_lt

/-- info: 'TDLean.Factor.Pure.get_trunc_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_trunc_ge

/-- info: 'TDLean.Factor.Pure.trunc_incl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_incl

/-- info: 'TDLean.Factor.Pure.trunc_agree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_agree

/-- info: 'TDLean.Factor.Pure.trunc_not_inverse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_not_inverse

/-- info: 'TDLean.Factor.Pure.trunc_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_mul

/-- info: 'TDLean.Factor.Pure.trunc_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_one

/-- info: 'TDLean.Factor.Pure.trunc_compat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.trunc_compat

/-- info: 'TDLean.Factor.Pure.Family.indep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Family.indep

/-- info: 'TDLean.Factor.Pure.colimLift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift

/-- info: 'TDLean.Factor.Pure.colimLift_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift_spec

/-- info: 'TDLean.Factor.Pure.colimLift_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift_respects

/-- info: 'TDLean.Factor.Pure.colimLift_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift_mul

/-- info: 'TDLean.Factor.Pure.colimLift_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift_one

/-- info: 'TDLean.Factor.Pure.colimLift_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.colimLift_unique

/-- info: 'TDLean.Factor.Pure.sq_not_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sq_not_closed

/-- info: 'TDLean.Factor.Pure.sq_covering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sq_covering

/-- info: 'TDLean.Factor.Pure.primorial_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primorial_zero

/-- info: 'TDLean.Factor.Pure.primorial_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primorial_succ

/-- info: 'TDLean.Factor.Pure.primorial_extends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primorial_extends

/-- info: 'TDLean.Factor.Pure.primorial_stage' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primorial_stage

/-- info: 'TDLean.Factor.Pure.eval_primorial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_primorial

/-- info: 'TDLean.Factor.Pure.primorialNat_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primorialNat_five

/-- info: 'TDLean.Factor.Pure.toProj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.toProj

/-- info: 'TDLean.Factor.Pure.toProj_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.toProj_injective

/-- info: 'TDLean.Factor.Pure.allOnes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.allOnes

/-- info: 'TDLean.Factor.Pure.allOnes_not_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.allOnes_not_graph
