/-
  TDLean.Audit.ConstructiveWave935 -- axiom guards for: the Paley–Wiener residue lemma for weights of bounded type (pw_zero, pw_res); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPWUp

/-! ### W935

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pu_exp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_exp_le

/-- info: 'TDLean.Constructive.Cx.pu_addq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_addq

/-- info: 'TDLean.Constructive.Cx.pu_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_arg

/-- info: 'TDLean.Constructive.Cx.pu_arg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_arg'

/-- info: 'TDLean.Constructive.Cx.pu_X_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_X_bd

/-- info: 'TDLean.Constructive.Cx.puXB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puXB

/-- info: 'TDLean.Constructive.Cx.pu_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_lb

/-- info: 'TDLean.Constructive.Cx.pu_Xs_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Xs_bd

/-- info: 'TDLean.Constructive.Cx.puK0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puK0

/-- info: 'TDLean.Constructive.Cx.pu_z4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_z4

/-- info: 'TDLean.Constructive.Cx.puG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puG

/-- info: 'TDLean.Constructive.Cx.puGEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puGEnt

/-- info: 'TDLean.Constructive.Cx.puG_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puG_exp

/-- info: 'TDLean.Constructive.Cx.puG_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puG_resp

/-- info: 'TDLean.Constructive.Cx.pu_k4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_k4_alg

/-- info: 'TDLean.Constructive.Cx.pu_far_mix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_far_mix

/-- info: 'TDLean.Constructive.Cx.pu_H0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_H0_bd

/-- info: 'TDLean.Constructive.Cx.pu_paE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_paE_le

/-- info: 'TDLean.Constructive.Cx.pu_kern_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_kern_bd

/-- info: 'TDLean.Constructive.Cx.puF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puF

/-- info: 'TDLean.Constructive.Cx.puF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puF_resp

/-- info: 'TDLean.Constructive.Cx.pu_locG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_locG

/-- info: 'TDLean.Constructive.Cx.pu_lock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_lock

/-- info: 'TDLean.Constructive.Cx.PuFar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PuFar

/-- info: 'TDLean.Constructive.Cx.pu_tdec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_tdec

/-- info: 'TDLean.Constructive.Cx.pu_L0_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_L0_pt

/-- info: 'TDLean.Constructive.Cx.pu_L0_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_L0_dec

/-- info: 'TDLean.Constructive.Cx.pu_G0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_G0_bd

/-- info: 'TDLean.Constructive.Cx.pu_L0_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_L0_loc

/-- info: 'TDLean.Constructive.Cx.pu_Y_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_far

/-- info: 'TDLean.Constructive.Cx.pu_Y_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_im

/-- info: 'TDLean.Constructive.Cx.pu_Y_im1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_im1

/-- info: 'TDLean.Constructive.Cx.pu_Y_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_norm

/-- info: 'TDLean.Constructive.Cx.pu_Y_normY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_normY

/-- info: 'TDLean.Constructive.Cx.pu_Y_mix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_mix

/-- info: 'TDLean.Constructive.Cx.pu_q4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_q4

/-- info: 'TDLean.Constructive.Cx.pu_Y_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_pt

/-- info: 'TDLean.Constructive.Cx.pu_Y_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_dec

/-- info: 'TDLean.Constructive.Cx.pu_GY_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_GY_bd

/-- info: 'TDLean.Constructive.Cx.pu_absY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_absY

/-- info: 'TDLean.Constructive.Cx.pu_absYp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_absYp

/-- info: 'TDLean.Constructive.Cx.pu_Y_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_loc

/-- info: 'TDLean.Constructive.Cx.pu_q_mix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_q_mix

/-- info: 'TDLean.Constructive.Cx.puCY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.puCY

/-- info: 'TDLean.Constructive.Cx.pu_Y_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_tail

/-- info: 'TDLean.Constructive.Cx.pu_Y_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_mid

/-- info: 'TDLean.Constructive.Cx.pu_sum_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_sum_eqv

/-- info: 'TDLean.Constructive.Cx.pu_Y_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_Y_int

/-- info: 'TDLean.Constructive.Cx.pu_vside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_vside

/-- info: 'TDLean.Constructive.Cx.pu_hy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_hy

/-- info: 'TDLean.Constructive.Cx.pu_hb1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_hb1

/-- info: 'TDLean.Constructive.Cx.pu_hb2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_hb2

/-- info: 'TDLean.Constructive.Cx.pu_pbox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_pbox

/-- info: 'TDLean.Constructive.Cx.pu_ucsR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_ucsR

/-- info: 'TDLean.Constructive.Cx.pu_rint_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_rint_zero

/-- info: 'TDLean.Constructive.Cx.pu_qx1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_qx1

/-- info: 'TDLean.Constructive.Cx.pu_qx2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_qx2

/-- info: 'TDLean.Constructive.Cx.pu_rint_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_rint_res

/-- info: 'TDLean.Constructive.Cx.pu_lim_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_lim_alg

/-- info: 'TDLean.Constructive.Cx.pw_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_main

/-- info: 'TDLean.Constructive.Cx.pu_farL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_farL

/-- info: 'TDLean.Constructive.Cx.pu_farU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pu_farU

/-- info: 'TDLean.Constructive.Cx.pw_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_zero

/-- info: 'TDLean.Constructive.Cx.pw_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_res
