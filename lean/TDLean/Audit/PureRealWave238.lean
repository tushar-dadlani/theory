/-
  TDLean.Audit.PureRealWave238 -- axiom guards for: PureReal H198 (CWindZeroLow308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CWindZeroLow308

/-! ### PureReal H198 (CWindZeroLow308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ntri2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ntri2L

/-- info: 'TDLean.PureReal.C.ntri2R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ntri2R

/-- info: 'TDLean.PureReal.C.ntri2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ntri2

/-- info: 'TDLean.PureReal.C.herr_e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.herr_e
