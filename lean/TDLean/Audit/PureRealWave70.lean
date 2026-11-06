/-
  TDLean.Audit.PureRealWave70 -- axiom guards for: H32: CGammaHolo.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGammaHolo

/-! ### H32: CGammaHolo

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.abs_of_nonposG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_of_nonposG

/-- info: 'TDLean.PureReal.C.shiftH_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftH_algL

/-- info: 'TDLean.PureReal.C.shiftH_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftH_algR

/-- info: 'TDLean.PureReal.C.shiftH_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftH_alg

/-- info: 'TDLean.PureReal.C.remG_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remG_algL

/-- info: 'TDLean.PureReal.C.remG_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remG_algR

/-- info: 'TDLean.PureReal.C.remG_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remG_alg

/-- info: 'TDLean.PureReal.C.rem3_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem3_algL

/-- info: 'TDLean.PureReal.C.rem3_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem3_algR

/-- info: 'TDLean.PureReal.C.rem3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem3_alg

/-- info: 'TDLean.PureReal.C.dlsub_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlsub_algL

/-- info: 'TDLean.PureReal.C.dlsub_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlsub_algR

/-- info: 'TDLean.PureReal.C.dlsub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlsub_alg

/-- info: 'TDLean.PureReal.C.sq_le_two_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_le_two_exp

/-- info: 'TDLean.PureReal.C.sqexp_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sqexp_le

/-- info: 'TDLean.PureReal.C.rexp_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rexp_right

/-- info: 'TDLean.PureReal.C.gKL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gKL

/-- info: 'TDLean.PureReal.C.inv2_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv2_eqv

/-- info: 'TDLean.PureReal.C.inv4_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv4_eqv

/-- info: 'TDLean.PureReal.C.rr_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_err

/-- info: 'TDLean.PureReal.C.rl_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rl_err

/-- info: 'TDLean.PureReal.C.rl_mid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rl_mid

/-- info: 'TDLean.PureReal.C.gdl_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gdl_err

/-- info: 'TDLean.PureReal.C.rexp_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rexp_left

/-- info: 'TDLean.PureReal.C.gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gd

/-- info: 'TDLean.PureReal.C.gu_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_shift

/-- info: 'TDLean.PureReal.C.gu_rem_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_rem_pt

/-- info: 'TDLean.PureReal.C.gu_rem_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_rem_right

/-- info: 'TDLean.PureReal.C.neg_qn_le_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_qn_le_zero

/-- info: 'TDLean.PureReal.C.qn_le_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qn_le_neg

/-- info: 'TDLean.PureReal.C.exp_left_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_left_le

/-- info: 'TDLean.PureReal.C.gu_rem_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_rem_left

/-- info: 'TDLean.PureReal.C.gd_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gd_norm

/-- info: 'TDLean.PureReal.C.gd_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gd_right

/-- info: 'TDLean.PureReal.C.le_one_add_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_one_add_sq

/-- info: 'TDLean.PureReal.C.gKD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gKD

/-- info: 'TDLean.PureReal.C.gd_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gd_left

/-- info: 'TDLean.PureReal.C.ofR_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_uc

/-- info: 'TDLean.PureReal.C.gB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gB

/-- info: 'TDLean.PureReal.C.gu_piece_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_piece_bd

/-- info: 'TDLean.PureReal.C.phd_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phd_uc

/-- info: 'TDLean.PureReal.C.gRd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gRd

/-- info: 'TDLean.PureReal.C.gLd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gLd

/-- info: 'TDLean.PureReal.C.argR_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.argR_ge

/-- info: 'TDLean.PureReal.C.argL_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.argL_le

/-- info: 'TDLean.PureReal.C.two_C_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_C_eqv

/-- info: 'TDLean.PureReal.C.gRd_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gRd_bound

/-- info: 'TDLean.PureReal.C.gLd_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gLd_bound

/-- info: 'TDLean.PureReal.C.piece_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piece_rem

/-- info: 'TDLean.PureReal.C.GD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GD

/-- info: 'TDLean.PureReal.C.two_C'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_C'

/-- info: 'TDLean.PureReal.C.hremR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hremR

/-- info: 'TDLean.PureReal.C.hremL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hremL

/-- info: 'TDLean.PureReal.C.GamD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GamD

/-- info: 'TDLean.PureReal.C.gω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gω

/-- info: 'TDLean.PureReal.C.Gam_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gam_hasDeriv

/-- info: 'TDLean.PureReal.C.dLim_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_bd

/-- info: 'TDLean.PureReal.C.Gam_holo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gam_holo
