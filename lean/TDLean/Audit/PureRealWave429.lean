/-
  TDLean.Audit.PureRealWave429 -- axiom guards for: PureReal H329 (CTuringPartial308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringPartial308

/-! ### PureReal H329 (CTuringPartial308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.tp_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tp_lo

/-- info: 'TDLean.PureReal.C.tp_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tp_hi
