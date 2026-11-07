/-
  TDLean.Audit.PureRealWave121 -- axiom guards for: H81: CLog1p2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLog1p2

/-! ### H81: CLog1p2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.half_addW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.half_addW

/-- info: 'TDLean.PureReal.C.eqv_of_sub_zeroW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_of_sub_zeroW

/-- info: 'TDLean.PureReal.C.R.cos_two_sinW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.cos_two_sinW

/-- info: 'TDLean.PureReal.C.R.le_of_sin_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.le_of_sin_zero

/-- info: 'TDLean.PureReal.C.R.cos_one_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.cos_one_zero

/-- info: 'TDLean.PureReal.C.exp_inj_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_inj_small

/-- info: 'TDLean.PureReal.C.log_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_one

/-- info: 'TDLean.PureReal.C.exp_neg_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_log

/-- info: 'TDLean.PureReal.C.abs_im_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_im_log

/-- info: 'TDLean.PureReal.C.log1p_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log1p_lip

/-- info: 'TDLean.PureReal.C.log_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_scale

/-- info: 'TDLean.PureReal.C.log_near1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_near1

/-- info: 'TDLean.PureReal.C.log1p_sharp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log1p_sharp

/-- info: 'TDLean.PureReal.C.log_shift5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_shift5
