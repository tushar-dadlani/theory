/-
  TDLean.Audit.PureRealWave183 -- axiom guards for: PureReal H143 (PThEAll).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PThEAll

/-! ### PureReal H143 (PThEAll)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.datE_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datE_len

/-- info: 'TDLean.PureReal.C.datE_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datE_sum

/-- info: 'TDLean.PureReal.C.datE_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datE_ok

/-- info: 'TDLean.PureReal.C.datE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.datE
