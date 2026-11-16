/-
  TDLean.Audit.PureRealWave443 -- axiom guards for: PureReal H343 (CLowPt308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLowPt308

/-! ### PureReal H343 (CLowPt308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.le_of_sq_le_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.le_of_sq_le_pos

/-- info: 'TDLean.PureReal.C.le_of_sq_le_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_of_sq_le_nn

/-- info: 'TDLean.PureReal.C.nsq_ge_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.nsq_ge_half

/-- info: 'TDLean.PureReal.C.norm_mul_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_mul_ge
