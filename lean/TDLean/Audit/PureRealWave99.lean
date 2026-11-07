/-
  TDLean.Audit.PureRealWave99 -- axiom guards for: H59: CArctanInv.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CArctanInv

/-! ### H59: CArctanInv

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.piHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.piHalf

/-- info: 'TDLean.PureReal.R.cos_piHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_piHalf

/-- info: 'TDLean.PureReal.R.one_le_piHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_piHalf

/-- info: 'TDLean.PureReal.R.piHalf_le_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.piHalf_le_two

/-- info: 'TDLean.PureReal.q85' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.q85

/-- info: 'TDLean.PureReal.R.piHalf_le_85' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.piHalf_le_85

/-- info: 'TDLean.PureReal.Q.clamp12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clamp12

/-- info: 'TDLean.PureReal.Q.clamp12_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clamp12_ge

/-- info: 'TDLean.PureReal.Q.clamp12_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clamp12_le

/-- info: 'TDLean.PureReal.Q.clamp12_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clamp12_close

/-- info: 'TDLean.PureReal.R.near12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.near12

/-- info: 'TDLean.PureReal.R.abs_le_two_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_two_of

/-- info: 'TDLean.PureReal.R.sin_ge_third_realP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_third_realP

/-- info: 'TDLean.PureReal.R.cos_slope_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_slope_real

/-- info: 'TDLean.PureReal.R.le_of_cos_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_cos_le

/-- info: 'TDLean.PureReal.R.le_piHalf_of_cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_piHalf_of_cos

/-- info: 'TDLean.PureReal.R.abs_le_piHalf_of_cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_piHalf_of_cos

/-- info: 'TDLean.PureReal.R.piHalf_add_third_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.piHalf_add_third_le

/-- info: 'TDLean.PureReal.R.abs_arctan_le_piHalf_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_arctan_le_piHalf_on

/-- info: 'TDLean.PureReal.R.abs_arctan_le_piHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_arctan_le_piHalf

/-- info: 'TDLean.PureReal.R.sin_piHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_piHalf

/-- info: 'TDLean.PureReal.R.cos_piHalf_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_piHalf_sub

/-- info: 'TDLean.PureReal.R.sin_piHalf_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_piHalf_sub

/-- info: 'TDLean.PureReal.C.logUp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.logUp

/-- info: 'TDLean.PureReal.C.exp_logUp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_logUp

/-- info: 'TDLean.PureReal.C.logDown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.logDown

/-- info: 'TDLean.PureReal.C.exp_logDown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_logDown
