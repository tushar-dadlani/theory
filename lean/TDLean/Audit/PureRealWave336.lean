/-
  TDLean.Audit.PureRealWave336 -- axiom guards for: PureReal H289 (CRH308K7308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRH308K7308

/-! ### PureReal H289 (CRH308K7308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.keyW3_b7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.keyW3_b7
