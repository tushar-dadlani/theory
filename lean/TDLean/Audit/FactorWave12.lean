/-
  TDLean.Audit.FactorWave12 -- axiom guards for: Factor wave 12: the prime enumeration and
  evaluation with no axioms (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureEval

/-! ### Factor wave 12: axiom-free enumeration and evaluation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.pow_add'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.pow_add'

/-- info: 'TDLean.Factor.Pure.prime_iff_lf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.prime_iff_lf

/-- info: 'TDLean.Factor.Pure.decPrime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decPrime

/-- info: 'TDLean.Factor.Pure.find_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.find_spec

/-- info: 'TDLean.Factor.Pure.nextPrime_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nextPrime_spec

/-- info: 'TDLean.Factor.Pure.nthPrime_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nthPrime_prime

/-- info: 'TDLean.Factor.Pure.nthPrime_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nthPrime_mono

/-- info: 'TDLean.Factor.Pure.nthPrime_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nthPrime_inj

/-- info: 'TDLean.Factor.Pure.nthPrime_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nthPrime_ge

/-- info: 'TDLean.Factor.Pure.primeIdx_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.primeIdx_spec

/-- info: 'TDLean.Factor.Pure.nthPrime_first' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.nthPrime_first

/-- info: 'TDLean.Factor.Pure.evalFrom_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalFrom_pos

/-- info: 'TDLean.Factor.Pure.eval_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_mul

/-- info: 'TDLean.Factor.Pure.eval_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_respects

/-- info: 'TDLean.Factor.Pure.eval_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_single

/-- info: 'TDLean.Factor.Pure.eval_extends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_extends

/-- info: 'TDLean.Factor.Pure.eval_stageVec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_stageVec

/-- info: 'TDLean.Factor.Pure.stageVecStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.stageVecStep

/-- info: 'TDLean.Factor.Pure.stageVec_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.stageVec_step

/-- info: 'TDLean.Factor.Pure.eval_stageVecStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_stageVecStep

/-- info: 'TDLean.Factor.Pure.stageVec_seven' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.stageVec_seven
