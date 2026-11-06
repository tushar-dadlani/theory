/-
  TDLean.Audit.PureRealWave95 -- axiom guards for: H55: CWindInt.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CWindInt

/-! ### H55: CWindInt

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.eqv_zero_of_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.eqv_zero_of_sq

/-- info: 'TDLean.PureReal.C.R.le_zero_of_one_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.le_zero_of_one_add

/-- info: 'TDLean.PureReal.C.R.exp_eq_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.exp_eq_one

/-- info: 'TDLean.PureReal.C.R.eq_one_of_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.eq_one_of_sq

/-- info: 'TDLean.PureReal.C.exp_one_parts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_one_parts
