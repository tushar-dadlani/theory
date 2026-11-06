/-
  TDLean.Audit.PureRealWave100 -- axiom guards for: H60: CMellin.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMellin

/-! ### H60: CMellin

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.two_le_piM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.two_le_piM

/-- info: 'TDLean.PureReal.R.pi_le_fourM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pi_le_fourM

/-- info: 'TDLean.PureReal.R.one_le_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_pi

/-- info: 'TDLean.PureReal.R.piPB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.piPB

/-- info: 'TDLean.PureReal.R.lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lpi

/-- info: 'TDLean.PureReal.R.exp_lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_lpi

/-- info: 'TDLean.PureReal.R.lpi_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lpi_nonneg

/-- info: 'TDLean.PureReal.R.Lm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lm

/-- info: 'TDLean.PureReal.R.Lm_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lm_nonneg

/-- info: 'TDLean.PureReal.R.exp_Lm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_Lm

/-- info: 'TDLean.PureReal.R.le_exp_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_exp_self

/-- info: 'TDLean.PureReal.LmB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LmB

/-- info: 'TDLean.PureReal.R.Lm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lm_le

/-- info: 'TDLean.PureReal.le_two_pow_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_two_pow_succ

/-- info: 'TDLean.PureReal.R.Lm_le_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lm_le_pow

/-- info: 'TDLean.PureReal.R.sig_le_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sig_le_exp

/-- info: 'TDLean.PureReal.sigP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sigP

/-- info: 'TDLean.PureReal.sigP_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sigP_facts

/-- info: 'TDLean.PureReal.thexp_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.thexp_left

/-- info: 'TDLean.PureReal.R.lam_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lam_ge

/-- info: 'TDLean.PureReal.thexp_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.thexp_right

/-- info: 'TDLean.PureReal.C.onemul_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.onemul_algL

/-- info: 'TDLean.PureReal.C.onemul_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.onemul_algR

/-- info: 'TDLean.PureReal.C.onemul_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.onemul_alg

/-- info: 'TDLean.PureReal.C.lexpb_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lexpb_algL

/-- info: 'TDLean.PureReal.C.lexpb_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lexpb_algR

/-- info: 'TDLean.PureReal.C.lexpb_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lexpb_alg

/-- info: 'TDLean.PureReal.C.swap3_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swap3_algL

/-- info: 'TDLean.PureReal.C.swap3_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swap3_algR

/-- info: 'TDLean.PureReal.C.swap3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swap3_alg

/-- info: 'TDLean.PureReal.C.thT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thT

/-- info: 'TDLean.PureReal.C.thK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thK

/-- info: 'TDLean.PureReal.C.prod_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prod_up

/-- info: 'TDLean.PureReal.C.tpbL_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tpbL_c

/-- info: 'TDLean.PureReal.C.tpbR_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tpbR_c

/-- info: 'TDLean.PureReal.C.tpbF_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tpbF_c

/-- info: 'TDLean.PureReal.C.thT_tpb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thT_tpb

/-- info: 'TDLean.PureReal.C.locuc_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_cmul

/-- info: 'TDLean.PureReal.C.expneg_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.expneg_cancel

/-- info: 'TDLean.PureReal.C.thT_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thT_eqv

/-- info: 'TDLean.PureReal.C.Lm_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lm_abs

/-- info: 'TDLean.PureReal.C.thT_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thT_locuc

/-- info: 'TDLean.PureReal.C.lexp_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lexp_alg

/-- info: 'TDLean.PureReal.C.thT_LInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thT_LInt

/-- info: 'TDLean.PureReal.C.zstrip_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zstrip_of

/-- info: 'TDLean.PureReal.C.zhalf_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zhalf_of

/-- info: 'TDLean.PureReal.C.npow_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npow_dbound

/-- info: 'TDLean.PureReal.C.dsum_npow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_npow

/-- info: 'TDLean.PureReal.C.dLim_zeta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_zeta

/-- info: 'TDLean.PureReal.C.mellin_psi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mellin_psi
