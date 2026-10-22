/-
  TDLean.Audit.PureRealWave6 -- axiom guards for: axiom-free reals, R6: derivatives with their
  modulus as data, the rules for constants, congruence, t ↦ F(−t) and products, the mean value
  inequality, zero derivative ⇒ constant, and exp' = exp
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ExpDeriv

/-! ### R6: derivatives

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.le_of_le_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_le_of_eqv

/-- info: 'TDLean.PureReal.R.le_of_eqv_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_eqv_of_le

/-- info: 'TDLean.PureReal.R.abs_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_respects

/-- info: 'TDLean.PureReal.R.add_le_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_le_add

/-- info: 'TDLean.PureReal.R.abs_ofQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_ofQ_le

/-- info: 'TDLean.PureReal.R.ofQ_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ_eqv

/-- info: 'TDLean.PureReal.R.abs_ofQ_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_ofQ_eqv

/-- info: 'TDLean.PureReal.R.ofQ_mulE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ_mulE

/-- info: 'TDLean.PureReal.R.abs_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_zero_eqv

/-- info: 'TDLean.PureReal.R.abs_neg_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_neg_eqv

/-- info: 'TDLean.PureReal.R.abs_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_nonneg

/-- info: 'TDLean.PureReal.R.abs_le_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_bound

/-- info: 'TDLean.PureReal.R.abs_neg_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_neg_mq

/-- info: 'TDLean.PureReal.R.le_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_mq

/-- info: 'TDLean.PureReal.R.pw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw

/-- info: 'TDLean.PureReal.Q.mul_le_mul_left'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_le_mul_left'

/-- info: 'TDLean.PureReal.err4_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.err4_le

/-- info: 'TDLean.PureReal.Q.abs_le_ceil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_le_ceil

/-- info: 'TDLean.PureReal.R.mul_le_mul_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_le_mul_ofQ

/-- info: 'TDLean.PureReal.R.abs_mul_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_le_of

/-- info: 'TDLean.PureReal.R.const_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.const_abs_le

/-- info: 'TDLean.PureReal.R.eqv_zero_of_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_zero_of_abs_le

/-- info: 'TDLean.PureReal.R.le_of_le_add_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_le_add_small

/-- info: 'TDLean.PureReal.R.HasDerivOnR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR

/-- info: 'TDLean.PureReal.R.small_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.small_mono

/-- info: 'TDLean.PureReal.R.rem_zero_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rem_zero_le

/-- info: 'TDLean.PureReal.R.HasDerivOnR.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.const

/-- info: 'TDLean.PureReal.R.HasDerivOnR.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.congr

/-- info: 'TDLean.PureReal.R.HasDerivOnR.comp_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.comp_neg

/-- info: 'TDLean.PureReal.prod_K_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.prod_K_le

/-- info: 'TDLean.PureReal.R.HasDerivOnR.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.mul

/-- info: 'TDLean.PureReal.R.mvPt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt

/-- info: 'TDLean.PureReal.R.mvStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvStep

/-- info: 'TDLean.PureReal.R.mvPt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt_zero

/-- info: 'TDLean.PureReal.R.mvPt_last' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt_last

/-- info: 'TDLean.PureReal.R.mvPt_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt_succ

/-- info: 'TDLean.PureReal.R.abs_ofQ_mul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_ofQ_mul_le

/-- info: 'TDLean.PureReal.R.mvPt_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt_bound

/-- info: 'TDLean.PureReal.mvN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mvN

/-- info: 'TDLean.PureReal.R.abs_sub_le_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sub_le_two

/-- info: 'TDLean.PureReal.R.mvStep_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvStep_small

/-- info: 'TDLean.PureReal.R.mvStep_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvStep_le

/-- info: 'TDLean.PureReal.R.mv_steps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mv_steps

/-- info: 'TDLean.PureReal.R.mean_value_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mean_value_le

/-- info: 'TDLean.PureReal.R.const_of_deriv_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.const_of_deriv_zero

/-- info: 'TDLean.PureReal.quad_term_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.quad_term_eqv

/-- info: 'TDLean.PureReal.tm2_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm2_le

/-- info: 'TDLean.PureReal.quad_base_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.quad_base_eqv

/-- info: 'TDLean.PureReal.quad_step_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.quad_step_eqv

/-- info: 'TDLean.PureReal.tay_quad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_quad

/-- info: 'TDLean.PureReal.deriv_split_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.deriv_split_eqv

/-- info: 'TDLean.PureReal.CC_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CC_eqv

/-- info: 'TDLean.PureReal.tay_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_deriv

/-- info: 'TDLean.PureReal.close3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.close3

/-- info: 'TDLean.PureReal.dM2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dM2

/-- info: 'TDLean.PureReal.dC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dC

/-- info: 'TDLean.PureReal.dZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dZ

/-- info: 'TDLean.PureReal.mq_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mq_up

/-- info: 'TDLean.PureReal.mq_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mq_sum

/-- info: 'TDLean.PureReal.im_le_err4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.im_le_err4

/-- info: 'TDLean.PureReal.two_le_err4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.two_le_err4

/-- info: 'TDLean.PureReal.Z_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z_eqv

/-- info: 'TDLean.PureReal.deriv_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.deriv_core

/-- info: 'TDLean.PureReal.quad_to_lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.quad_to_lin

/-- info: 'TDLean.PureReal.final_err_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.final_err_eqv

/-- info: 'TDLean.PureReal.sum4_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sum4_le

/-- info: 'TDLean.PureReal.le_two_succ_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_two_succ_of

/-- info: 'TDLean.PureReal.R.exp_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_hasDerivR
