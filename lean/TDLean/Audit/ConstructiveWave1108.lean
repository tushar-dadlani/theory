/-
  TDLean.Audit.ConstructiveWave1108 -- axiom guards for: kernel bounds and the line identity for the moments (qz_mu, qz_mP_bd, qz_line); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftK

/-! ### W1108

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qz3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz3

/-- info: 'TDLean.Constructive.Cx.qz3_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz3_pos

/-- info: 'TDLean.Constructive.Cx.qz3_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz3_nonneg

/-- info: 'TDLean.Constructive.Cx.qzB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qzB

/-- info: 'TDLean.Constructive.Cx.qzB_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qzB_nonneg

/-- info: 'TDLean.Constructive.Cx.qz_nsq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_nsq_one

/-- info: 'TDLean.Constructive.Cx.qz_nsq9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_nsq9

/-- info: 'TDLean.Constructive.Cx.qz_q9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_q9

/-- info: 'TDLean.Constructive.Cx.qz_nsq_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_nsq_pow

/-- info: 'TDLean.Constructive.Cx.qz_two_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_two_sq

/-- info: 'TDLean.Constructive.Cx.qz_pos2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_pos2

/-- info: 'TDLean.Constructive.Cx.qz_norm_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_norm_pow

/-- info: 'TDLean.Constructive.Cx.qz_nsq_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_nsq_re

/-- info: 'TDLean.Constructive.Cx.qz_nsq_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_nsq_im

/-- info: 'TDLean.Constructive.Cx.qz_pw_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_pw_mul

/-- info: 'TDLean.Constructive.Cx.qz_pw_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_pw_one

/-- info: 'TDLean.Constructive.Cx.qz_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_mu

/-- info: 'TDLean.Constructive.Cx.qz_ofR_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_ofR_fact

/-- info: 'TDLean.Constructive.Cx.qz_kB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_kB

/-- info: 'TDLean.Constructive.Cx.qz_mu_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_mu_bd

/-- info: 'TDLean.Constructive.Cx.qz_half_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_half_sum

/-- info: 'TDLean.Constructive.Cx.qz_half_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_half_bd

/-- info: 'TDLean.Constructive.Cx.qz_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_ap

/-- info: 'TDLean.Constructive.Cx.qz_mP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_mP_bd

/-- info: 'TDLean.Constructive.Cx.qz_kinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_kinv

/-- info: 'TDLean.Constructive.Cx.qz_kpow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_kpow_bd

/-- info: 'TDLean.Constructive.Cx.qz_P_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_P_bd

/-- info: 'TDLean.Constructive.Cx.qz_wC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_wC

/-- info: 'TDLean.Constructive.Cx.qz_wD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_wD

/-- info: 'TDLean.Constructive.Cx.qz_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_three

/-- info: 'TDLean.Constructive.Cx.qz_A' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_A

/-- info: 'TDLean.Constructive.Cx.qz_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_B

/-- info: 'TDLean.Constructive.Cx.qz_rE_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_rE_in

/-- info: 'TDLean.Constructive.Cx.qz_kA_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_kA_eq

/-- info: 'TDLean.Constructive.Cx.qz_kB_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_kB_eq

/-- info: 'TDLean.Constructive.Cx.qz_P_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_P_alg

/-- info: 'TDLean.Constructive.Cx.qz_P_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_P_line

/-- info: 'TDLean.Constructive.Cx.qz_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qz_line
