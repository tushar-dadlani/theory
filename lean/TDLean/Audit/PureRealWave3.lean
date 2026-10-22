/-
  TDLean.Audit.PureRealWave3 -- axiom guards for: axiom-free reals, R3: the order of Z and the
  rationals (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ZOrder
import TDLean.PureReal.Rat

/-! ### R3: the order of Z and the rationals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Z.nat_le_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.nat_le_cancel

/-- info: 'TDLean.PureReal.Z.le_cancel_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_cancel_add

/-- info: 'TDLean.PureReal.Z.lt_cancel_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_cancel_add

/-- info: 'TDLean.PureReal.Z.lt_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_respects

/-- info: 'TDLean.PureReal.Z.le_of_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_sum

/-- info: 'TDLean.PureReal.Z.add_lt_add_of_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_lt_add_of_lt_of_le

/-- info: 'TDLean.PureReal.Z.lt_of_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_sum

/-- info: 'TDLean.PureReal.Z.nonneg_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.nonneg_sub

/-- info: 'TDLean.PureReal.Z.le_of_nonneg_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_nonneg_sub

/-- info: 'TDLean.PureReal.Z.pos_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.pos_sub

/-- info: 'TDLean.PureReal.Z.lt_of_pos_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_pos_sub

/-- info: 'TDLean.PureReal.Z.lt_of_not_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_not_le

/-- info: 'TDLean.PureReal.Z.le_of_not_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_not_lt

/-- info: 'TDLean.PureReal.Z.not_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.not_lt_of_le

/-- info: 'TDLean.PureReal.Z.lt_of_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_lt_of_le

/-- info: 'TDLean.PureReal.Z.lt_of_le_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_le_of_lt

/-- info: 'TDLean.PureReal.Z.mul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_pos

/-- info: 'TDLean.PureReal.Z.mul_le_mul_nonneg_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_le_mul_nonneg_right

/-- info: 'TDLean.PureReal.Z.mul_le_mul_nonneg_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_le_mul_nonneg_left

/-- info: 'TDLean.PureReal.Z.mul_lt_mul_pos_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_lt_mul_pos_right

/-- info: 'TDLean.PureReal.Z.le_of_mul_le_mul_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_mul_le_mul_right

/-- info: 'TDLean.PureReal.Z.lt_of_mul_lt_mul_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_of_mul_lt_mul_right

/-- info: 'TDLean.PureReal.Z.eqv_of_mul_eqv_mul_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.eqv_of_mul_eqv_mul_right

/-- info: 'TDLean.PureReal.Z.ofNat_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_nonneg

/-- info: 'TDLean.PureReal.Z.ofNat_succ_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_succ_pos

/-- info: 'TDLean.PureReal.Z.absZ_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_cases

/-- info: 'TDLean.PureReal.Z.le_absZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_absZ

/-- info: 'TDLean.PureReal.Z.neg_le_absZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_le_absZ

/-- info: 'TDLean.PureReal.Z.absZ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_le

/-- info: 'TDLean.PureReal.Z.absZ_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_add_le

/-- info: 'TDLean.PureReal.Z.absZ_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_respects

/-- info: 'TDLean.PureReal.Z.absZ_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_neg

/-- info: 'TDLean.PureReal.Z.absZ_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_unique

/-- info: 'TDLean.PureReal.Z.absZ_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_mul

/-- info: 'TDLean.PureReal.Z.absZ_of_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absZ_of_nonneg

/-- info: 'TDLean.PureReal.Q.dnn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.dnn

/-- info: 'TDLean.PureReal.Q.Eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.Eqv

/-- info: 'TDLean.PureReal.Q.Le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.Le

/-- info: 'TDLean.PureReal.Q.Lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.Lt

/-- info: 'TDLean.PureReal.Q.ofZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofZ

/-- info: 'TDLean.PureReal.Q.invSucc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc

/-- info: 'TDLean.PureReal.Q.frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.frac

/-- info: 'TDLean.PureReal.Q.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add

/-- info: 'TDLean.PureReal.Q.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg

/-- info: 'TDLean.PureReal.Q.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub

/-- info: 'TDLean.PureReal.Q.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul

/-- info: 'TDLean.PureReal.Q.abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs

/-- info: 'TDLean.PureReal.Q.eqv_refl'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.eqv_refl'

/-- info: 'TDLean.PureReal.Q.eqv_symm'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.eqv_symm'

/-- info: 'TDLean.PureReal.Q.eqv_trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.eqv_trans'

/-- info: 'TDLean.PureReal.Q.le_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_refl

/-- info: 'TDLean.PureReal.Q.le_of_eqv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_eqv'

/-- info: 'TDLean.PureReal.Q.le_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_trans

/-- info: 'TDLean.PureReal.Q.le_of_eqv_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_eqv_of_le

/-- info: 'TDLean.PureReal.Q.le_of_le_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_le_of_eqv

/-- info: 'TDLean.PureReal.Q.le_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_antisymm

/-- info: 'TDLean.PureReal.Q.add_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_respects

/-- info: 'TDLean.PureReal.Q.mul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_respects

/-- info: 'TDLean.PureReal.Q.neg_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_respects

/-- info: 'TDLean.PureReal.Q.sub_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_respects

/-- info: 'TDLean.PureReal.Q.add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_comm

/-- info: 'TDLean.PureReal.Q.add_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_assoc

/-- info: 'TDLean.PureReal.Q.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_comm

/-- info: 'TDLean.PureReal.Q.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_assoc

/-- info: 'TDLean.PureReal.Q.mul_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_add

/-- info: 'TDLean.PureReal.Q.add_neg_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_neg_self

/-- info: 'TDLean.PureReal.Q.add_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_zero

/-- info: 'TDLean.PureReal.Q.zero_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.zero_add

/-- info: 'TDLean.PureReal.Q.mul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_one

/-- info: 'TDLean.PureReal.Q.one_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.one_mul

/-- info: 'TDLean.PureReal.Q.sub_add_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_add_sub

/-- info: 'TDLean.PureReal.Q.neg_sub_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_sub_neg

/-- info: 'TDLean.PureReal.Q.sub_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_comm

/-- info: 'TDLean.PureReal.Q.add_add_add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_add_add_comm

/-- info: 'TDLean.PureReal.Q.telescope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.telescope

/-- info: 'TDLean.PureReal.Q.mul_sub_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_sub_mul

/-- info: 'TDLean.PureReal.Q.eq_add_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.eq_add_sub

/-- info: 'TDLean.PureReal.Q.sub_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_split

/-- info: 'TDLean.PureReal.Q.sub_split3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_split3

/-- info: 'TDLean.PureReal.Q.ofZ_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofZ_add

/-- info: 'TDLean.PureReal.Q.ofZ_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofZ_mul

/-- info: 'TDLean.PureReal.Q.invSucc_double' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_double

/-- info: 'TDLean.PureReal.Q.six_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.six_bound

/-- info: 'TDLean.PureReal.Q.crit_bound_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.crit_bound_eqv

/-- info: 'TDLean.PureReal.Q.add_le_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_le_add

/-- info: 'TDLean.PureReal.Q.num_nonneg_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.num_nonneg_of_le

/-- info: 'TDLean.PureReal.Q.le_of_num_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_num_nonneg

/-- info: 'TDLean.PureReal.Q.add_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_nonneg

/-- info: 'TDLean.PureReal.Q.le_add_of_nonneg_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_of_nonneg_right

/-- info: 'TDLean.PureReal.Q.le_add_of_nonneg_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_of_nonneg_left

/-- info: 'TDLean.PureReal.Q.le_add_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_of_le

/-- info: 'TDLean.PureReal.Q.mul_le_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_le_mul

/-- info: 'TDLean.PureReal.Q.le_of_add_le_add_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_add_le_add_right

/-- info: 'TDLean.PureReal.Q.invSucc_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_nonneg

/-- info: 'TDLean.PureReal.Q.invSucc_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_pos

/-- info: 'TDLean.PureReal.Q.invSucc_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_le_one

/-- info: 'TDLean.PureReal.Q.invSucc_anti' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_anti

/-- info: 'TDLean.PureReal.Q.frac_le_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.frac_le_frac

/-- info: 'TDLean.PureReal.Q.ofZ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofZ_le

/-- info: 'TDLean.PureReal.Q.ofNat_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofNat_nonneg

/-- info: 'TDLean.PureReal.Q.ofNat_mul_invSucc_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.ofNat_mul_invSucc_le

/-- info: 'TDLean.PureReal.Q.abs_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_nonneg

/-- info: 'TDLean.PureReal.Q.abs_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_add_le

/-- info: 'TDLean.PureReal.Q.abs_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_respects

/-- info: 'TDLean.PureReal.Q.abs_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_neg

/-- info: 'TDLean.PureReal.Q.abs_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_mul

/-- info: 'TDLean.PureReal.Q.abs_sub_self_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_sub_self_le

/-- info: 'TDLean.PureReal.Q.abs_le_absnum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_le_absnum

/-- info: 'TDLean.PureReal.Q.abs_sub_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_sub_le_of

/-- info: 'TDLean.PureReal.Q.le_add_of_abs_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_of_abs_sub_le

/-- info: 'TDLean.PureReal.Q.one_le_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.one_le_of_pos

/-- info: 'TDLean.PureReal.Q.le_of_forall_le_add_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_forall_le_add_frac

/-- info: 'TDLean.PureReal.Q.inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.inv

/-- info: 'TDLean.PureReal.Q.num_pos_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.num_pos_of_ge

/-- info: 'TDLean.PureReal.Q.den_le_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.den_le_of_ge

/-- info: 'TDLean.PureReal.Q.inv_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.inv_sub_le

/-- info: 'TDLean.PureReal.Q.mul_inv_sub_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_inv_sub_one

/-- info: 'TDLean.PureReal.Q.abs_inv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_inv_le

/-- info: 'TDLean.PureReal.Q.lt_irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_irrefl

/-- info: 'TDLean.PureReal.Q.le_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_lt

/-- info: 'TDLean.PureReal.Q.lt_of_le_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_le_of_lt

/-- info: 'TDLean.PureReal.Q.lt_of_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_lt_of_le

/-- info: 'TDLean.PureReal.Q.not_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.not_lt_of_le

/-- info: 'TDLean.PureReal.Q.lt_of_not_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_not_le

/-- info: 'TDLean.PureReal.Q.le_of_not_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_not_lt

/-- info: 'TDLean.PureReal.Q.add_lt_add_of_lt_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_lt_add_of_lt_of_le

/-- info: 'TDLean.PureReal.Q.lt_of_add_lt_add_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_add_lt_add_right

/-- info: 'TDLean.PureReal.Q.lt_of_double_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_double_lt

/-- info: 'TDLean.PureReal.Q.invSucc_lt_double' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_lt_double

/-- info: 'TDLean.PureReal.Q.gap_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.gap_frac
