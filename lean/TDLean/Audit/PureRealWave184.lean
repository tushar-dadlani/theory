/-
  TDLean.Audit.PureRealWave184 -- axiom guards for: PureReal H144 (PThP0All).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PThP0All

/-! ### PureReal H144 (PThP0All)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.datP0_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP0_len

/-- info: 'TDLean.PureReal.C.datP0_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP0_ok

/-- info: 'TDLean.PureReal.C.datP0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datP0
