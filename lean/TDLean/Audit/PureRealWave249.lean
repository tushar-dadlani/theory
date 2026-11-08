/-
  TDLean.Audit.PureRealWave249 -- axiom guards for: PureReal H209 (CExpRemK308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CExpRemK308

/-! ### PureReal H209 (CExpRemK308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.tm_antiK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_antiK

/-- info: 'TDLean.PureReal.C.tm_le_oneK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_le_oneK

/-- info: 'TDLean.PureReal.C.psumN_remK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN_remK

/-- info: 'TDLean.PureReal.C.exp_remK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_remK
