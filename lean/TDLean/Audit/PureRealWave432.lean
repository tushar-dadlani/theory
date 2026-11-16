/-
  TDLean.Audit.PureRealWave432 -- axiom guards for: PureReal H332 (CTuringDom308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringDom308

/-! ### PureReal H332 (CTuringDom308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rHalf_FD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHalf_FD
