/-
  TDLean.Audit.PureRealWave338 -- axiom guards for: PureReal H291 (CRH308K9308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRH308K9308

/-! ### PureReal H291 (CRH308K9308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.keyW3_b9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.keyW3_b9
