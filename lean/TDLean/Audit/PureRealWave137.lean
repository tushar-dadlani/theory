/-
  TDLean.Audit.PureRealWave137 -- axiom guards for: H97: CGamLow.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamLow

/-! ### H97: CGamLow

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.normSq_ofR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_ofR

/-- info: 'TDLean.PureReal.C.normSq_ofR_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_ofR_mul

/-- info: 'TDLean.PureReal.C.normSq_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_exp

/-- info: 'TDLean.PureReal.C.R.pw_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.pw_exp

/-- info: 'TDLean.PureReal.C.mq_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_pow

/-- info: 'TDLean.PureReal.C.mqle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mqle

/-- info: 'TDLean.PureReal.C.mq_addR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_addR

/-- info: 'TDLean.PureReal.C.E1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.E1

/-- info: 'TDLean.PureReal.C.E1_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.E1_eq

/-- info: 'TDLean.PureReal.C.one_le_E1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_E1

/-- info: 'TDLean.PureReal.C.exp_one_le_E1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_one_le_E1

/-- info: 'TDLean.PureReal.C.exp_mq_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_mq_eqv

/-- info: 'TDLean.PureReal.C.exp_le_E1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_le_E1

/-- info: 'TDLean.PureReal.C.one_le_pow'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_pow'

/-- info: 'TDLean.PureReal.C.qn_inv_pred' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qn_inv_pred

/-- info: 'TDLean.PureReal.C.exp_neg_ge_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_ge_b

/-- info: 'TDLean.PureReal.C.exp_neg_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_ge

/-- info: 'TDLean.PureReal.C.R.lpi_le4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.lpi_le4

/-- info: 'TDLean.PureReal.C.exp_lpi_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_lpi_low

/-- info: 'TDLean.PureReal.C.sc_plip_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_plip_algL

/-- info: 'TDLean.PureReal.C.sc_plip_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_plip_algR

/-- info: 'TDLean.PureReal.C.sc_plip_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_plip_alg

/-- info: 'TDLean.PureReal.C.xxn_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xxn_algL

/-- info: 'TDLean.PureReal.C.xxn_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xxn_algR

/-- info: 'TDLean.PureReal.C.xxn_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xxn_alg

/-- info: 'TDLean.PureReal.C.sc_shift_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_shift_algL

/-- info: 'TDLean.PureReal.C.sc_shift_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_shift_algR

/-- info: 'TDLean.PureReal.C.sc_shift_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_shift_alg

/-- info: 'TDLean.PureReal.C.sc_ph_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_ph_algL

/-- info: 'TDLean.PureReal.C.sc_ph_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_ph_algR

/-- info: 'TDLean.PureReal.C.sc_ph_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sc_ph_alg

/-- info: 'TDLean.PureReal.C.lsub0_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lsub0_algL

/-- info: 'TDLean.PureReal.C.lsub0_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lsub0_algR

/-- info: 'TDLean.PureReal.C.lsub0_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lsub0_alg

/-- info: 'TDLean.PureReal.C.wk_LD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wk_LD

/-- info: 'TDLean.PureReal.C.plip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.plip

/-- info: 'TDLean.PureReal.C.norm_half_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_half_le

/-- info: 'TDLean.PureReal.C.lgD_norm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgD_norm_le

/-- info: 'TDLean.PureReal.C.phC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phC

/-- info: 'TDLean.PureReal.C.phk_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phk_lip

/-- info: 'TDLean.PureReal.C.R.neg_abs_le_self'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.neg_abs_le_self'

/-- info: 'TDLean.PureReal.C.gpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt

/-- info: 'TDLean.PureReal.C.gpt_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_re

/-- info: 'TDLean.PureReal.C.gpt_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_im

/-- info: 'TDLean.PureReal.C.gpt_norm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_norm_le

/-- info: 'TDLean.PureReal.C.gpt_norm_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_norm_ge

/-- info: 'TDLean.PureReal.C.gpt_re_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_re_ge

/-- info: 'TDLean.PureReal.C.gpt_normSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gpt_normSq

/-- info: 'TDLean.PureReal.C.R.one_le_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.one_le_mul

/-- info: 'TDLean.PureReal.C.gam_gpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gam_gpt

/-- info: 'TDLean.PureReal.C.gK2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gK2

/-- info: 'TDLean.PureReal.C.gk2_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gk2_alg

/-- info: 'TDLean.PureReal.C.sx_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sx_algL

/-- info: 'TDLean.PureReal.C.sx_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sx_algR

/-- info: 'TDLean.PureReal.C.sx_diff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sx_diff

/-- info: 'TDLean.PureReal.C.neg_dbl_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_dbl_alg

/-- info: 'TDLean.PureReal.C.one_mul_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_mul_alg

/-- info: 'TDLean.PureReal.C.gam_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gam_low

/-- info: 'TDLean.PureReal.C.shN_re_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shN_re_ge

/-- info: 'TDLean.PureReal.C.norm_shN_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_shN_le

/-- info: 'TDLean.PureReal.C.gam_pp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gam_pp

/-- info: 'TDLean.PureReal.C.Pp_norm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Pp_norm_le

/-- info: 'TDLean.PureReal.C.KG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.KG

/-- info: 'TDLean.PureReal.C.kg_arith' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.kg_arith

/-- info: 'TDLean.PureReal.C.norm_shN_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_shN_ge

/-- info: 'TDLean.PureReal.C.normSq_le_P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_le_P

/-- info: 'TDLean.PureReal.C.gam_shift_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gam_shift_low
