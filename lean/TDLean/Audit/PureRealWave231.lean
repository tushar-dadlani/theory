/-
  TDLean.Audit.PureRealWave231 -- axiom guards for: PureReal H191 (CArgSmall308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CArgSmall308

/-! ### PureReal H191 (CArgSmall308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zetaC_near_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_near_exp

/-- info: 'TDLean.PureReal.C.arg_near_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.arg_near_one

/-- info: 'TDLean.PureReal.C.rpow1_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow1_half

/-- info: 'TDLean.PureReal.C.two_pow_pred' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_pow_pred

/-- info: 'TDLean.PureReal.C.inv_half_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_half_q

/-- info: 'TDLean.PureReal.C.two_pow_step_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_pow_step_q

/-- info: 'TDLean.PureReal.C.rpow_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow_split

/-- info: 'TDLean.PureReal.C.rpowNeg_two_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpowNeg_two_pow

/-- info: 'TDLean.PureReal.C.zNc_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zNc_mono

/-- info: 'TDLean.PureReal.C.zNc_le_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zNc_le_pow

/-- info: 'TDLean.PureReal.C.two_pow_inv_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_pow_inv_half

/-- info: 'TDLean.PureReal.C.zlogR_im_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zlogR_im_small
