/-
  TDLean.Audit.PureRealWave315 -- axiom guards for: PureReal H268 (CStirConst1000308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CStirConst1000308

/-! ### PureReal H268 (CStirConst1000308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.q_div32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_div32

/-- info: 'TDLean.PureReal.C.stZ2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stZ2

/-- info: 'TDLean.PureReal.C.stZ1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stZ1

/-- info: 'TDLean.PureReal.C.stOK32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stOK32

/-- info: 'TDLean.PureReal.C.stir_box32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stir_box32

/-- info: 'TDLean.PureReal.C.stirD1000' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stirD1000

/-- info: 'TDLean.PureReal.C.stirD1000_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stirD1000_ok

/-- info: 'TDLean.PureReal.C.stir_bracket' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stir_bracket
