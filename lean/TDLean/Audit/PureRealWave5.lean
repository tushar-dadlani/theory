/-
  TDLean.Audit.PureRealWave5 -- axiom guards for: axiom-free reals, R5: limits, exp,
  exp(x + y) = exp x * exp y, exp x > 0, exp x * exp(-x) = 1
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ExpAdd

/-! ### R5: limits and exp

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.lim_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lim_bound

/-- info: 'TDLean.PureReal.Q.lim_spec_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lim_spec_bound

/-- info: 'TDLean.PureReal.R.Near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Near

/-- info: 'TDLean.PureReal.CauchySeq.lim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CauchySeq.lim

/-- info: 'TDLean.PureReal.CauchySeq.lim_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CauchySeq.lim_spec

/-- info: 'TDLean.PureReal.Q.le_abs_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_abs_self

/-- info: 'TDLean.PureReal.Q.abs_of_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_of_nonneg

/-- info: 'TDLean.PureReal.Q.one_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.one_nonneg

/-- info: 'TDLean.PureReal.Q.ceilQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ceilQ

/-- info: 'TDLean.PureReal.Q.ceilQ_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ceilQ_pos

/-- info: 'TDLean.PureReal.Q.le_ceil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_ceil

/-- info: 'TDLean.PureReal.tm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm

/-- info: 'TDLean.PureReal.tay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay

/-- info: 'TDLean.PureReal.tm_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_nonneg

/-- info: 'TDLean.PureReal.tay_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_nonneg

/-- info: 'TDLean.PureReal.abs_tm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tm_le

/-- info: 'TDLean.PureReal.half_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.half_step

/-- info: 'TDLean.PureReal.tm_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_half

/-- info: 'TDLean.PureReal.le_succ_of_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_succ_of_le'

/-- info: 'TDLean.PureReal.tay_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_tail

/-- info: 'TDLean.PureReal.abs_tay_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tay_sub_le

/-- info: 'TDLean.PureReal.tay_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_close

/-- info: 'TDLean.PureReal.tm_pow_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_pow_le

/-- info: 'TDLean.PureReal.le_invSucc_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_invSucc_of

/-- info: 'TDLean.PureReal.Abd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Abd

/-- info: 'TDLean.PureReal.Cbd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cbd

/-- info: 'TDLean.PureReal.deg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.deg

/-- info: 'TDLean.PureReal.le_deg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_deg

/-- info: 'TDLean.PureReal.tm_deg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_deg_le

/-- info: 'TDLean.PureReal.abs_tm_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tm_sub

/-- info: 'TDLean.PureReal.abs_tay_sub_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tay_sub_lip

/-- info: 'TDLean.PureReal.tay_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_mono

/-- info: 'TDLean.PureReal.tay_le_Cbd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_le_Cbd

/-- info: 'TDLean.PureReal.tay_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_lip

/-- info: 'TDLean.PureReal.tm_le_tay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_le_tay

/-- info: 'TDLean.PureReal.abs_tay_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tay_le

/-- info: 'TDLean.PureReal.abs_tay_le_Cbd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tay_le_Cbd

/-- info: 'TDLean.PureReal.expIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.expIdx

/-- info: 'TDLean.PureReal.le_expIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_expIdx

/-- info: 'TDLean.PureReal.lip_idx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.lip_idx

/-- info: 'TDLean.PureReal.R.exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp

/-- info: 'TDLean.PureReal.err4_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.err4_eqv

/-- info: 'TDLean.PureReal.R.exp_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_respects

/-- info: 'TDLean.PureReal.tay_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_zero

/-- info: 'TDLean.PureReal.R.exp_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_zero

/-- info: 'TDLean.PureReal.read_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.read_le

/-- info: 'TDLean.PureReal.R.exp_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_bounded

/-- info: 'TDLean.PureReal.add_sub_cancel_left'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.add_sub_cancel_left'

/-- info: 'TDLean.PureReal.succ_sub_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.succ_sub_of_le

/-- info: 'TDLean.PureReal.succ_sub_succ'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.succ_sub_succ'

/-- info: 'TDLean.PureReal.sumTo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo

/-- info: 'TDLean.PureReal.tay_eq_sumTo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_eq_sumTo

/-- info: 'TDLean.PureReal.sumTo_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_congr

/-- info: 'TDLean.PureReal.sumTo_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_add

/-- info: 'TDLean.PureReal.sumTo_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_sub

/-- info: 'TDLean.PureReal.mul_sumTo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mul_sumTo

/-- info: 'TDLean.PureReal.sumTo_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_mul

/-- info: 'TDLean.PureReal.sumTo_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_shift

/-- info: 'TDLean.PureReal.abs_sumTo_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_sumTo_le

/-- info: 'TDLean.PureReal.sumTo_const_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sumTo_const_le

/-- info: 'TDLean.PureReal.eqv_zero_of_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.eqv_zero_of_num

/-- info: 'TDLean.PureReal.add_zero_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.add_zero_of

/-- info: 'TDLean.PureReal.tm_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_add

/-- info: 'TDLean.PureReal.fubini' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.fubini

/-- info: 'TDLean.PureReal.tay_add_tri' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_add_tri

/-- info: 'TDLean.PureReal.tay_mul_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_mul_sub

/-- info: 'TDLean.PureReal.tm_anti' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_anti

/-- info: 'TDLean.PureReal.abs_sub_le_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_sub_le_add

/-- info: 'TDLean.PureReal.le_two_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_two_mul

/-- info: 'TDLean.PureReal.two_sub_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.two_sub_eq

/-- info: 'TDLean.PureReal.prod_term_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.prod_term_le

/-- info: 'TDLean.PureReal.pe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pe

/-- info: 'TDLean.PureReal.pdeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pdeg

/-- info: 'TDLean.PureReal.pe_arith' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pe_arith

/-- info: 'TDLean.PureReal.le_pdeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_pdeg

/-- info: 'TDLean.PureReal.tay_mul_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_mul_close

/-- info: 'TDLean.PureReal.sub_split4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sub_split4

/-- info: 'TDLean.PureReal.quarter_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.quarter_eqv

/-- info: 'TDLean.PureReal.idx_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.idx_bound

/-- info: 'TDLean.PureReal.R.exp_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_add

/-- info: 'TDLean.PureReal.tm_nonneg_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_nonneg_of

/-- info: 'TDLean.PureReal.one_le_tay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_le_tay

/-- info: 'TDLean.PureReal.tm_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm_respects

/-- info: 'TDLean.PureReal.tay_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_respects

/-- info: 'TDLean.PureReal.neg_nonneg_of_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.neg_nonneg_of_not

/-- info: 'TDLean.PureReal.abs_neg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_neg_le

/-- info: 'TDLean.PureReal.lower_of_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.lower_of_mul

/-- info: 'TDLean.PureReal.tay_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tay_lower

/-- info: 'TDLean.PureReal.R.expPosBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.expPosBound

/-- info: 'TDLean.PureReal.invSucc_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.invSucc_lt

/-- info: 'TDLean.PureReal.R.PosBound.toPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.toPos

/-- info: 'TDLean.PureReal.R.exp_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_pos

/-- info: 'TDLean.PureReal.R.exp_mul_exp_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_mul_exp_neg
