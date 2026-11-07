/-
  TDLean.Audit.PureRealWave135 -- axiom guards for: H95: CGammaLeft.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGammaLeft

/-! ### H95: CGammaLeft

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.Pp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Pp

/-- info: 'TDLean.PureReal.C.shN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shN

/-- info: 'TDLean.PureReal.C.shN_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shN_succ

/-- info: 'TDLean.PureReal.C.shN_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shN_zero
