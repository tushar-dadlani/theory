/-
  TDLean.Audit.PureRealWave101 -- axiom guards for: H61: CLineTrunc.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLineTrunc

/-! ### H61: CLineTrunc

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.truncb_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.truncb_algL

/-- info: 'TDLean.PureReal.C.truncb_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.truncb_algR

/-- info: 'TDLean.PureReal.C.truncb_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.truncb_alg

/-- info: 'TDLean.PureReal.C.mq_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_abs_le

/-- info: 'TDLean.PureReal.C.mq_abs_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_abs_le'

/-- info: 'TDLean.PureReal.C.zero_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_abs_le

/-- info: 'TDLean.PureReal.C.q01_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q01_lt

/-- info: 'TDLean.PureReal.C.qn_pos_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qn_pos_succ

/-- info: 'TDLean.PureReal.C.hpiece_dsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpiece_dsum

/-- info: 'TDLean.PureReal.C.z0n' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.z0n

/-- info: 'TDLean.PureReal.C.negmq_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negmq_abs_le

/-- info: 'TDLean.PureReal.C.hpiece_dsum_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpiece_dsum_neg

/-- info: 'TDLean.PureReal.C.trunc_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.trunc_alg

/-- info: 'TDLean.PureReal.C.LInt_trunc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LInt_trunc
