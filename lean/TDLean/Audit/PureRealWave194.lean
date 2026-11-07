/-
  TDLean.Audit.PureRealWave194 -- axiom guards for: PureReal H154 (CWindPtInt308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CWindPtInt308

/-! ### PureReal H154 (CWindPtInt308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.side_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_exp

/-- info: 'TDLean.PureReal.C.wside_h' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wside_h

/-- info: 'TDLean.PureReal.C.wside_v' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wside_v

/-- info: 'TDLean.PureReal.C.wint_int' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wint_int
