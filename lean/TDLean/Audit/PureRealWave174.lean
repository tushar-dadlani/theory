/-
  TDLean.Audit.PureRealWave174 -- axiom guards for: PureReal H134 (CThetaMom).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaMom

/-! ### PureReal H134 (CThetaMom)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.mom_cert0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_cert0

/-- info: 'TDLean.PureReal.C.mom_cert1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_cert1
