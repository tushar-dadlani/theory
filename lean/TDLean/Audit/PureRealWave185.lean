/-
  TDLean.Audit.PureRealWave185 -- axiom guards for: PureReal H145 (PThP1All).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PThP1All

/-! ### PureReal H145 (PThP1All)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.datP1_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP1_len

/-- info: 'TDLean.PureReal.C.datP1_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP1_ok

/-- info: 'TDLean.PureReal.C.datP1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP1
