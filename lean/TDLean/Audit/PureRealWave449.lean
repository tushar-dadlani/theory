/-
  TDLean.Audit.PureRealWave449 -- axiom guards for: PureReal H349 (CThetaQuarter308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaQuarter308

/-! ### PureReal H349 (CThetaQuarter308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zcut_quarter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcut_quarter
