/-
  TDLean.Audit.ConstructiveWave1059 -- axiom guards for: the damped Li weight: holomorphy and bounds (lw_holo, lw_H_bd); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiWt

/-! ### W1059

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HoloR.lwmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.lwmul

/-- info: 'TDLean.Constructive.Cx.lwI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwI

/-- info: 'TDLean.Constructive.Cx.lwV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwV

/-- info: 'TDLean.Constructive.Cx.lwV'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwV'

/-- info: 'TDLean.Constructive.Cx.hpx_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpx_half

/-- info: 'TDLean.Constructive.Cx.hpy_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpy_zero

/-- info: 'TDLean.Constructive.Cx.lw_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_box

/-- info: 'TDLean.Constructive.Cx.lw_Kb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_Kb

/-- info: 'TDLean.Constructive.Cx.lw_Ib' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_Ib

/-- info: 'TDLean.Constructive.Cx.lw_Kd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_Kd

/-- info: 'TDLean.Constructive.Cx.lw_Ku' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_Ku

/-- info: 'TDLean.Constructive.Cx.lw_holoV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_holoV

/-- info: 'TDLean.Constructive.Cx.lwm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwm1

/-- info: 'TDLean.Constructive.Cx.norm_lwm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_lwm1

/-- info: 'TDLean.Constructive.Cx.lwG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwG

/-- info: 'TDLean.Constructive.Cx.lwG'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwG'

/-- info: 'TDLean.Constructive.Cx.lw_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_holo

/-- info: 'TDLean.Constructive.Cx.lw_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_eqv

/-- info: 'TDLean.Constructive.Cx.lw_ps_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_ps_alg

/-- info: 'TDLean.Constructive.Cx.lw_1u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_1u

/-- info: 'TDLean.Constructive.Cx.lw_pow_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_pow_sub

/-- info: 'TDLean.Constructive.Cx.lw_W_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_W_le

/-- info: 'TDLean.Constructive.Cx.lw_pw2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_pw2

/-- info: 'TDLean.Constructive.Cx.lw_W_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_W_crude

/-- info: 'TDLean.Constructive.Cx.lw_le_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_le_of_sq

/-- info: 'TDLean.Constructive.Cx.lw_qA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_qA

/-- info: 'TDLean.Constructive.Cx.lw_qc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_qc

/-- info: 'TDLean.Constructive.Cx.norm_hf_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_hf_eqv

/-- info: 'TDLean.Constructive.Cx.lw_K_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_K_le

/-- info: 'TDLean.Constructive.Cx.lw_AB_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_AB_alg

/-- info: 'TDLean.Constructive.Cx.lw_AB_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_AB_fin

/-- info: 'TDLean.Constructive.Cx.lw_AB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_AB

/-- info: 'TDLean.Constructive.Cx.lw_H_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_H_alg

/-- info: 'TDLean.Constructive.Cx.lw_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_H

/-- info: 'TDLean.Constructive.Cx.lw_negsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_negsub

/-- info: 'TDLean.Constructive.Cx.lw_H_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lw_H_bd
