/-
  TDLean.Audit.PureRealWave440 -- axiom guards for: PureReal H340 (CPiCert308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CPiCert308

/-! ### PureReal H340 (CPiCert308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.qpiU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qpiU

/-- info: 'TDLean.PureReal.C.piHalf_le_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piHalf_le_cert
