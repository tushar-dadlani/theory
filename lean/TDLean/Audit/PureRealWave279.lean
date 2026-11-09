/-
  TDLean.Audit.PureRealWave279 -- axiom guards for: PureReal H239 (CTuringNum308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringNum308

/-! ### PureReal H239 (CTuringNum308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.logC_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.logC_respects

/-- info: 'TDLean.PureReal.C.abs_le_bothN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_le_bothN

/-- info: 'TDLean.PureReal.C.side_num_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_num_bd
