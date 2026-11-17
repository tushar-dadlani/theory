/-
  TDLean.Audit.PureRealWave540 -- axiom guards for: PureReal H440 (PRamMoment).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamMoment

/-! ### PureReal H440 (PRamMoment)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vadd

/-- info: 'TDLean.PureReal.Ram.vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale

/-- info: 'TDLean.PureReal.Ram.inner' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner

/-- info: 'TDLean.PureReal.Ram.veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.veqv

/-- info: 'TDLean.PureReal.Ram.onesQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.onesQ

/-- info: 'TDLean.PureReal.Ram.zerosQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zerosQ

/-- info: 'TDLean.PureReal.Ram.qp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp

/-- info: 'TDLean.PureReal.Ram.veqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.veqv_refl

/-- info: 'TDLean.PureReal.Ram.veqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.veqv_symm

/-- info: 'TDLean.PureReal.Ram.veqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.veqv_trans

/-- info: 'TDLean.PureReal.Ram.veqv_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.veqv_len

/-- info: 'TDLean.PureReal.Ram.vadd_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vadd_veqv

/-- info: 'TDLean.PureReal.Ram.vscale_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_veqv

/-- info: 'TDLean.PureReal.Ram.vscale_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_vscale

/-- info: 'TDLean.PureReal.Ram.vscale_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_len

/-- info: 'TDLean.PureReal.Ram.vadd_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vadd_len

/-- info: 'TDLean.PureReal.Ram.onesQ_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.onesQ_len

/-- info: 'TDLean.PureReal.Ram.dot_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_veqv

/-- info: 'TDLean.PureReal.Ram.dot_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_vadd

/-- info: 'TDLean.PureReal.Ram.dot_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_vscale

/-- info: 'TDLean.PureReal.Ram.applyA_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA_len

/-- info: 'TDLean.PureReal.Ram.applyA_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA_veqv

/-- info: 'TDLean.PureReal.Ram.applyA_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA_vadd

/-- info: 'TDLean.PureReal.Ram.applyA_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA_vscale

/-- info: 'TDLean.PureReal.Ram.powA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA

/-- info: 'TDLean.PureReal.Ram.powA_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_veqv

/-- info: 'TDLean.PureReal.Ram.powA_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_vadd

/-- info: 'TDLean.PureReal.Ram.powA_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_vscale

/-- info: 'TDLean.PureReal.Ram.powA_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_shift

/-- info: 'TDLean.PureReal.Ram.powA_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_len

/-- info: 'TDLean.PureReal.Ram.inner_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_comm

/-- info: 'TDLean.PureReal.Ram.inner_veqv_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_veqv_r

/-- info: 'TDLean.PureReal.Ram.inner_veqv_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_veqv_l

/-- info: 'TDLean.PureReal.Ram.inner_vscale_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_vscale_l

/-- info: 'TDLean.PureReal.Ram.inner_applyA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_applyA

/-- info: 'TDLean.PureReal.Ram.inner_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_self

/-- info: 'TDLean.PureReal.Ram.sqSum_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_veqv

/-- info: 'TDLean.PureReal.Ram.sumQ_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumQ_veqv

/-- info: 'TDLean.PureReal.Ram.sqSum_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_vscale

/-- info: 'TDLean.PureReal.Ram.sqSum_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_vadd

/-- info: 'TDLean.PureReal.Ram.sqSum_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_nonneg

/-- info: 'TDLean.PureReal.Ram.inner_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_ones

/-- info: 'TDLean.PureReal.Ram.sumQ_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumQ_ones

/-- info: 'TDLean.PureReal.Ram.sqSum_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_ones

/-- info: 'TDLean.PureReal.Ram.zipCons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zipCons

/-- info: 'TDLean.PureReal.Ram.transp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.transp

/-- info: 'TDLean.PureReal.Ram.qfA_nil_v' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_nil_v

/-- info: 'TDLean.PureReal.Ram.qfA_col' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_col

/-- info: 'TDLean.PureReal.Ram.qfA_zipCons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_zipCons

/-- info: 'TDLean.PureReal.Ram.qfA_transp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_transp

/-- info: 'TDLean.PureReal.Ram.inner_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_sym

/-- info: 'TDLean.PureReal.Ram.inner_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_shift

/-- info: 'TDLean.PureReal.Ram.zsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zsum

/-- info: 'TDLean.PureReal.Ram.rowsOk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rowsOk

/-- info: 'TDLean.PureReal.Ram.dotZ_onesQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dotZ_onesQ

/-- info: 'TDLean.PureReal.Ram.applyA_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA_ones

/-- info: 'TDLean.PureReal.Ram.powA_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.powA_ones

/-- info: 'TDLean.PureReal.Ram.sum_applyA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sum_applyA

/-- info: 'TDLean.PureReal.Ram.map_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.map_len

/-- info: 'TDLean.PureReal.Ram.adjRows_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.adjRows_len

/-- info: 'TDLean.PureReal.Ram.zero_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zero_sum

/-- info: 'TDLean.PureReal.Ram.ram_iter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ram_iter

/-- info: 'TDLean.PureReal.Ram.sumQ_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumQ_vadd

/-- info: 'TDLean.PureReal.Ram.sumQ_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumQ_vscale

/-- info: 'TDLean.PureReal.Ram.split3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.split3

/-- info: 'TDLean.PureReal.Ram.inner_vscale_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_vscale_r

/-- info: 'TDLean.PureReal.Ram.inner_onesR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_onesR

/-- info: 'TDLean.PureReal.Ram.split_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.split_bound

/-- info: 'TDLean.PureReal.Ram.unitsQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.unitsQ

/-- info: 'TDLean.PureReal.Ram.trA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.trA

/-- info: 'TDLean.PureReal.Ram.allUnit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allUnit

/-- info: 'TDLean.PureReal.Ram.zerosQ_props' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zerosQ_props

/-- info: 'TDLean.PureReal.Ram.allUnit_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allUnit_shift

/-- info: 'TDLean.PureReal.Ram.unitsQ_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.unitsQ_ok

/-- info: 'TDLean.PureReal.Ram.q_le_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_le_cancel

/-- info: 'TDLean.PureReal.Ram.zq_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_succ

/-- info: 'TDLean.PureReal.Ram.q_mul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_mul_pos

/-- info: 'TDLean.PureReal.Ram.qp_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp_nonneg

/-- info: 'TDLean.PureReal.Ram.zq_pos_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_pos_nat

/-- info: 'TDLean.PureReal.Ram.sum_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sum_step

/-- info: 'TDLean.PureReal.Ram.moment_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.moment_even
