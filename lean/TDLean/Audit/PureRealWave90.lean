/-
  TDLean.Audit.PureRealWave90 -- axiom guards for: H50: CIntDom.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CIntDom

/-! ### H50: CIntDom

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.three_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.three_err

/-- info: 'TDLean.PureReal.R.le_add_abs_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_add_abs_sub

/-- info: 'TDLean.PureReal.R.abs_le_sub_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_sub_add

/-- info: 'TDLean.PureReal.R.sumR_abs2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_abs2

/-- info: 'TDLean.PureReal.R.RS_dom2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_dom2

/-- info: 'TDLean.PureReal.R.integral_dom2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_dom2

/-- info: 'TDLean.PureReal.C.intI_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_dom

/-- info: 'TDLean.PureReal.C.dsum_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_dom

/-- info: 'TDLean.PureReal.C.dLim_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_dom
