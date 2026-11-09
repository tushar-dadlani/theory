/-
  TDLean.Audit.PureRealWave281 -- axiom guards for: PureReal H241 (CSideFarNum308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideFarNum308

/-! ### PureReal H241 (CSideFarNum308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sfn_qn_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sfn_qn_le

/-- info: 'TDLean.PureReal.C.pcChkF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pcChkF

/-- info: 'TDLean.PureReal.C.piece_logbox_far' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piece_logbox_far

/-- info: 'TDLean.PureReal.C.side_far_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_far_num
