/-
  TDLean.Audit.PureRealWave98 -- axiom guards for: H58: CLogC.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLogC

/-! ### H58: CLogC

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.log_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_respects

/-- info: 'TDLean.PureReal.R.le_of_le_imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_le_imp

/-- info: 'TDLean.PureReal.R.PosBound.sumSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.sumSq

/-- info: 'TDLean.PureReal.R.exp_half_log_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_half_log_sq

/-- info: 'TDLean.PureReal.R.mul_div_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_div_cancel

/-- info: 'TDLean.PureReal.R.log_re_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_re_sq

/-- info: 'TDLean.PureReal.R.sqrtP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sqrtP

/-- info: 'TDLean.PureReal.R.sqrtP_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sqrtP_pos

/-- info: 'TDLean.PureReal.R.sqrtP_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sqrtP_sq

/-- info: 'TDLean.PureReal.R.sqrtP_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sqrtP_respects

/-- info: 'TDLean.PureReal.R.sqrtP_of_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sqrtP_of_sq

/-- info: 'TDLean.PureReal.R.exp_sq_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_sq_norm

/-- info: 'TDLean.PureReal.C.log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log

/-- info: 'TDLean.PureReal.C.cexp_parts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_parts

/-- info: 'TDLean.PureReal.C.exp_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_log

/-- info: 'TDLean.PureReal.C.log_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_respects

/-- info: 'TDLean.PureReal.C.exp_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_conj
