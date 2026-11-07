/-
  TDLean.Audit.PureRealWave150 -- axiom guards for: H110: CExpFix.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CExpFix

/-! ### H110: CExpFix

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.pow2_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow2_pos

/-- info: 'TDLean.PureReal.C.rdnC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rdnC

/-- info: 'TDLean.PureReal.C.rupC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rupC

/-- info: 'TDLean.PureReal.C.rdn_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rdn_spec

/-- info: 'TDLean.PureReal.C.rdn_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rdn_le

/-- info: 'TDLean.PureReal.C.rdn_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rdn_nonneg

/-- info: 'TDLean.PureReal.C.rup_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rup_ge

/-- info: 'TDLean.PureReal.C.tmLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tmLo

/-- info: 'TDLean.PureReal.C.tmHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tmHi

/-- info: 'TDLean.PureReal.C.tayLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tayLo

/-- info: 'TDLean.PureReal.C.mul3_leQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul3_leQ

/-- info: 'TDLean.PureReal.C.tmLo_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tmLo_spec

/-- info: 'TDLean.PureReal.C.tm_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_nonneg'

/-- info: 'TDLean.PureReal.C.tmHi_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tmHi_spec

/-- info: 'TDLean.PureReal.C.tayLo_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tayLo_le

/-- info: 'TDLean.PureReal.C.exp_lo_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_lo_pos

/-- info: 'TDLean.PureReal.C.exp_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_inv

/-- info: 'TDLean.PureReal.C.efix_alg1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.efix_alg1

/-- info: 'TDLean.PureReal.C.exp_neg_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_lo

/-- info: 'TDLean.PureReal.C.exp_neg_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_hi

/-- info: 'TDLean.PureReal.C.stepLoF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepLoF

/-- info: 'TDLean.PureReal.C.stepHiF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepHiF

/-- info: 'TDLean.PureReal.C.stepLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepLo

/-- info: 'TDLean.PureReal.C.stepHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepHi

/-- info: 'TDLean.PureReal.C.stepLo_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepLo_succ

/-- info: 'TDLean.PureReal.C.stepHi_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepHi_succ

/-- info: 'TDLean.PureReal.C.tay_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tay_succ

/-- info: 'TDLean.PureReal.C.tm_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_succ

/-- info: 'TDLean.PureReal.C.stepLo_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepLo_spec

/-- info: 'TDLean.PureReal.C.stepHi_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stepHi_spec

/-- info: 'TDLean.PureReal.C.exp_lo_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_lo_step

/-- info: 'TDLean.PureReal.C.exp_hi_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_hi_step

/-- info: 'TDLean.PureReal.C.exp1_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp1_check
