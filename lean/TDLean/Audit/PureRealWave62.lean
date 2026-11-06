/-
  TDLean.Audit.PureRealWave62 -- axiom guards for: H24: the terms n^-s of a Dirichlet series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CDirichlet

/-! ### H24: the terms n^-s of a Dirichlet series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.abs_mul_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_eqv

/-- info: 'TDLean.PureReal.R.sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sub_nonneg

/-- info: 'TDLean.PureReal.R.le_of_sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_sub_nonneg

/-- info: 'TDLean.PureReal.R.not_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.not_lt_of_le

/-- info: 'TDLean.PureReal.R.mul_le_mul_right_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_le_mul_right_r

/-- info: 'TDLean.PureReal.R.ofQ_mul_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ_mul_nonneg

/-- info: 'TDLean.PureReal.R.ge_of_abs_add'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ge_of_abs_add'

/-- info: 'TDLean.PureReal.R.mvPt_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvPt_ge

/-- info: 'TDLean.PureReal.R.mvStep_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mvStep_nonneg

/-- info: 'TDLean.PureReal.R.abs_zero_of_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_zero_of_self

/-- info: 'TDLean.PureReal.R.cmp_steps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cmp_steps

/-- info: 'TDLean.PureReal.R.mean_value_cmp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mean_value_cmp

/-- info: 'TDLean.PureReal.R.abs_zero_le_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_zero_le_zero

/-- info: 'TDLean.PureReal.R.dom2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.dom2

/-- info: 'TDLean.PureReal.R.dom2_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.dom2_left

/-- info: 'TDLean.PureReal.R.dom2_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.dom2_right

/-- info: 'TDLean.PureReal.R.one_le_dom2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_dom2

/-- info: 'TDLean.PureReal.R.exp_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_mono

/-- info: 'TDLean.PureReal.R.one_le_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_exp

/-- info: 'TDLean.PureReal.R.one_add_le_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_add_le_exp

/-- info: 'TDLean.PureReal.R.neg_zero_eqv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg_zero_eqv'

/-- info: 'TDLean.PureReal.R.one_sub_le_exp_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_sub_le_exp_neg

/-- info: 'TDLean.PureReal.R.lnat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat

/-- info: 'TDLean.PureReal.R.exp_lnat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_lnat

/-- info: 'TDLean.PureReal.R.lnat_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_le

/-- info: 'TDLean.PureReal.R.lnat_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_nonneg

/-- info: 'TDLean.PureReal.R.eqv_of_exp_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_of_exp_eqv

/-- info: 'TDLean.PureReal.R.lnat_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_zero

/-- info: 'TDLean.PureReal.R.exp_neg_lnat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_lnat

/-- info: 'TDLean.PureReal.R.lnat_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_gap

/-- info: 'TDLean.PureReal.one_le_mq_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_le_mq_succ

/-- info: 'TDLean.PureReal.one_le_mq_succ'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_le_mq_succ'

/-- info: 'TDLean.PureReal.R.mul_le_mul_left'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_le_mul_left'

/-- info: 'TDLean.PureReal.R.cos_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_sq_le

/-- info: 'TDLean.PureReal.R.sin_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_sq_le

/-- info: 'TDLean.PureReal.R.rpowNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpowNeg

/-- info: 'TDLean.PureReal.R.rpow_anti' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_anti

/-- info: 'TDLean.PureReal.R.rpow_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_nonneg

/-- info: 'TDLean.PureReal.R.rpow_telescope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_telescope

/-- info: 'TDLean.PureReal.R.abs_mul_le_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_le_self

/-- info: 'TDLean.PureReal.C.npowN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npowN

/-- info: 'TDLean.PureReal.C.npowN_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npowN_respects

/-- info: 'TDLean.PureReal.C.negZeroL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negZeroL

/-- info: 'TDLean.PureReal.C.neg_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_zero_eqv

/-- info: 'TDLean.PureReal.C.npowN_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npowN_zero

/-- info: 'TDLean.PureReal.C.n1_npowN_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_npowN_le
