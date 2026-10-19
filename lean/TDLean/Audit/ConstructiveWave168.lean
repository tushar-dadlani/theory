/-
  TDLean.Audit.ConstructiveWave168 -- axiom guards for: Constructive ladder --
  the scale data for Kneser's lemma

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKnData

/-- info: 'TDLean.Constructive.Q.qpw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.qpw

/-- info: 'TDLean.Constructive.Cx.pw_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_ofQ

/-- info: 'TDLean.Constructive.Cx.R.pw_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pw_mul

/-- info: 'TDLean.Constructive.Cx.R.pw_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pw_pw

/-- info: 'TDLean.Constructive.Cx.R.pw_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pw_le_one

/-- info: 'TDLean.Constructive.Cx.R.pw_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pw_anti

/-- info: 'TDLean.Constructive.Cx.pw_g_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_g_G

/-- info: 'TDLean.Constructive.Cx.findIdx_min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.findIdx_min

/-- info: 'TDLean.Constructive.Cx.chat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chat

/-- info: 'TDLean.Constructive.Cx.topOK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.topOK

/-- info: 'TDLean.Constructive.Cx.tstar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tstar

/-- info: 'TDLean.Constructive.Cx.chat_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chat_ge

/-- info: 'TDLean.Constructive.Cx.chat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chat_le

/-- info: 'TDLean.Constructive.Cx.chat_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chat_nonneg

/-- info: 'TDLean.Constructive.Cx.kM_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kM_pos

/-- info: 'TDLean.Constructive.Cx.two_eps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_eps_le

/-- info: 'TDLean.Constructive.Cx.chat_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chat_bound

/-- info: 'TDLean.Constructive.Cx.R.pw_mono_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pw_mono_exp

/-- info: 'TDLean.Constructive.Cx.g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0

/-- info: 'TDLean.Constructive.Cx.g1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g1

/-- info: 'TDLean.Constructive.Cx.uval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uval

/-- info: 'TDLean.Constructive.Cx.K_gK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_gK

/-- info: 'TDLean.Constructive.Cx.pw_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_mq

/-- info: 'TDLean.Constructive.Cx.topOK_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.topOK_max

/-- info: 'TDLean.Constructive.Cx.tstar_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tstar_ok

/-- info: 'TDLean.Constructive.Cx.tstar_min' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tstar_min

/-- info: 'TDLean.Constructive.Cx.badTop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.badTop

/-- info: 'TDLean.Constructive.Cx.kj0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kj0

/-- info: 'TDLean.Constructive.Cx.kval_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kval_succ

/-- info: 'TDLean.Constructive.Cx.pw_one_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_one_eqv

/-- info: 'TDLean.Constructive.Cx.kj0_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kj0_spec

/-- info: 'TDLean.Constructive.Cx.Q_eqv_of_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q_eqv_of_R

/-- info: 'TDLean.Constructive.Cx.ku_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_nonneg

/-- info: 'TDLean.Constructive.Cx.ku_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_scale

/-- info: 'TDLean.Constructive.Cx.kval_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kval_shift

/-- info: 'TDLean.Constructive.Cx.qpos_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpos_num

/-- info: 'TDLean.Constructive.Cx.qpos_of_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpos_of_num

/-- info: 'TDLean.Constructive.Cx.qpos_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpos_mul

/-- info: 'TDLean.Constructive.Cx.qpw_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_pos

/-- info: 'TDLean.Constructive.Cx.kLow_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kLow_pos

/-- info: 'TDLean.Constructive.Cx.ku_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_low

/-- info: 'TDLean.Constructive.Cx.ksc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ksc

/-- info: 'TDLean.Constructive.Cx.ksc_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ksc_spec

/-- info: 'TDLean.Constructive.Cx.tstar_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tstar_le

/-- info: 'TDLean.Constructive.Cx.ku_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_eq

/-- info: 'TDLean.Constructive.Cx.kτ_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kτ_nonneg

/-- info: 'TDLean.Constructive.Cx.kτ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kτ_le

/-- info: 'TDLean.Constructive.Cx.ku_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_ge

/-- info: 'TDLean.Constructive.Cx.ku_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ku_le

/-- info: 'TDLean.Constructive.Cx.kdelta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kdelta

/-- info: 'TDLean.Constructive.Cx.kval_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kval_nonneg

/-- info: 'TDLean.Constructive.Cx.kscale_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kscale_facts

/-- info: 'TDLean.Constructive.Cx.invSucc_le_gpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc_le_gpow

/-- info: 'TDLean.Constructive.Cx.kτ_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kτ_low
