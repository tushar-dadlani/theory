/-
  TDLean.Audit.PureRealWave71 -- axiom guards for: H33: CSubst.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSubst

/-! ### H33: CSubst

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.step_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_shift

/-- info: 'TDLean.PureReal.pt_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_shift

/-- info: 'TDLean.PureReal.R.integral_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_shift

/-- info: 'TDLean.PureReal.R.sumR_shift1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_shift1

/-- info: 'TDLean.PureReal.R.sumR_rev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_rev

/-- info: 'TDLean.PureReal.step_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_nonneg

/-- info: 'TDLean.PureReal.R.RS_right_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_right_close

/-- info: 'TDLean.PureReal.step_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_refl

/-- info: 'TDLean.PureReal.pt_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_refl

/-- info: 'TDLean.PureReal.R.integral_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_refl

/-- info: 'TDLean.PureReal.C.intI_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_shift

/-- info: 'TDLean.PureReal.C.intI_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_refl
