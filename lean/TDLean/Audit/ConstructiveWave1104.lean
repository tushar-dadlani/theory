/-
  TDLean.Audit.ConstructiveWave1104 -- axiom guards for: Laplace moments for the one-parameter Weil function: the kernel in closed form and an exponential size bound (qm_closed, qm_Q_le); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftM

/-! ### W1104

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qj_derRM_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_derRM_mul

/-- info: 'TDLean.Constructive.Cx.qj_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_ftc

/-- info: 'TDLean.Constructive.Cx.qjF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qjF

/-- info: 'TDLean.Constructive.Cx.qj_pw_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_pw_resp

/-- info: 'TDLean.Constructive.Cx.qj_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_resp

/-- info: 'TDLean.Constructive.Cx.qjω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qjω

/-- info: 'TDLean.Constructive.Cx.qj_eE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_eE_bd

/-- info: 'TDLean.Constructive.Cx.qj_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_locuc

/-- info: 'TDLean.Constructive.Cx.qjg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qjg

/-- info: 'TDLean.Constructive.Cx.qj_der_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_der_alg

/-- info: 'TDLean.Constructive.Cx.qj_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_der

/-- info: 'TDLean.Constructive.Cx.qj_at0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qj_at0

/-- info: 'TDLean.Constructive.Cx.qmF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmF

/-- info: 'TDLean.Constructive.Cx.qm_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_re

/-- info: 'TDLean.Constructive.Cx.qm_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_norm

/-- info: 'TDLean.Constructive.Cx.qm_expo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_expo

/-- info: 'TDLean.Constructive.Cx.qm_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_rdecay

/-- info: 'TDLean.Constructive.Cx.qmu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmu

/-- info: 'TDLean.Constructive.Cx.qm_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_g

/-- info: 'TDLean.Constructive.Cx.qm_rec_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_rec_alg

/-- info: 'TDLean.Constructive.Cx.qm_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_rec

/-- info: 'TDLean.Constructive.Cx.qm_pt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_pt0

/-- info: 'TDLean.Constructive.Cx.qm_hlf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_hlf_le

/-- info: 'TDLean.Constructive.Cx.qm_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_zero

/-- info: 'TDLean.Constructive.Cx.qmpw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmpw

/-- info: 'TDLean.Constructive.Cx.qmpw_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmpw_resp

/-- info: 'TDLean.Constructive.Cx.qm_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_ofR_mul

/-- info: 'TDLean.Constructive.Cx.qm_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_step_alg

/-- info: 'TDLean.Constructive.Cx.qm_swap_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_swap_alg

/-- info: 'TDLean.Constructive.Cx.qm_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_closed

/-- info: 'TDLean.Constructive.Cx.qm_half_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_half_norm

/-- info: 'TDLean.Constructive.Cx.qm_cos_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_cos_le

/-- info: 'TDLean.Constructive.Cx.qm_edge_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_edge_le

/-- info: 'TDLean.Constructive.Cx.qm_Q_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_Q_le

/-- info: 'TDLean.Constructive.Cx.qm_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_three

/-- info: 'TDLean.Constructive.Cx.qmQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmQ

/-- info: 'TDLean.Constructive.Cx.qmB3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmB3

/-- info: 'TDLean.Constructive.Cx.qm_F3_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_F3_bd

/-- info: 'TDLean.Constructive.Cx.qm_Q_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_Q_bd

/-- info: 'TDLean.Constructive.Cx.qmQω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmQω

/-- info: 'TDLean.Constructive.Cx.qmQ_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmQ_locuc

/-- info: 'TDLean.Constructive.Cx.qmQ_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmQ_rdecay

/-- info: 'TDLean.Constructive.Cx.qmA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmA

/-- info: 'TDLean.Constructive.Cx.qmB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmB

/-- info: 'TDLean.Constructive.Cx.qm_lo1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_lo1

/-- info: 'TDLean.Constructive.Cx.qm_lo1'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_lo1'

/-- info: 'TDLean.Constructive.Cx.qmA_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmA_re

/-- info: 'TDLean.Constructive.Cx.qmB_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmB_re

/-- info: 'TDLean.Constructive.Cx.qmP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmP

/-- info: 'TDLean.Constructive.Cx.qm_expo_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_expo_alg

/-- info: 'TDLean.Constructive.Cx.qm_expo_alg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_expo_alg'

/-- info: 'TDLean.Constructive.Cx.qm_cos_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_cos_alg

/-- info: 'TDLean.Constructive.Cx.qm_cos_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_cos_pt

/-- info: 'TDLean.Constructive.Cx.qm_cos_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_cos_rdecay

/-- info: 'TDLean.Constructive.Cx.qm_cos_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_cos_int
