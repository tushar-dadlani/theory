/-
  TDLean.Audit.ConstructiveWave865 -- axiom guards for: the digamma term of the explicit formula as a named line integral (psiRE, wPsi); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPsi

/-! ### W865

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.bound_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.bound_q

/-- info: 'TDLean.Constructive.R.bound_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.bound_le_abs

/-- info: 'TDLean.Constructive.Cx.locuc_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_loc

/-- info: 'TDLean.Constructive.Cx.rE_sub_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_sub_norm

/-- info: 'TDLean.Constructive.Cx.locuc_rE_ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_rE_ent

/-- info: 'TDLean.Constructive.Cx.polE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polE_bd

/-- info: 'TDLean.Constructive.Cx.hf_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hf_sub_alg

/-- info: 'TDLean.Constructive.Cx.inv_lipW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_lipW

/-- info: 'TDLean.Constructive.Cx.pole_lip_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole_lip_gen

/-- info: 'TDLean.Constructive.Cx.rE_sub_norm'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_sub_norm'

/-- info: 'TDLean.Constructive.Cx.polE_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polE_lip

/-- info: 'TDLean.Constructive.Cx.polE_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polE_loc

/-- info: 'TDLean.Constructive.Cx.tfW_rE_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_rE_bd0

/-- info: 'TDLean.Constructive.Cx.wp_le_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wp_le_add

/-- info: 'TDLean.Constructive.Cx.nn_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nn_sq

/-- info: 'TDLean.Constructive.Cx.sq1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq1_le

/-- info: 'TDLean.Constructive.Cx.lin1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin1_le

/-- info: 'TDLean.Constructive.Cx.tfW_rE_bd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_rE_bd3

/-- info: 'TDLean.Constructive.Cx.rWA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rWA

/-- info: 'TDLean.Constructive.Cx.rWA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rWA_bd

/-- info: 'TDLean.Constructive.Cx.rWA_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rWA_in

/-- info: 'TDLean.Constructive.Cx.mX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mX

/-- info: 'TDLean.Constructive.Cx.P1_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P1_uc

/-- info: 'TDLean.Constructive.Cx.QfE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QfE

/-- info: 'TDLean.Constructive.Cx.QfE_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QfE_loc

/-- info: 'TDLean.Constructive.Cx.psw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psw_alg

/-- info: 'TDLean.Constructive.Cx.psiW_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiW_split

/-- info: 'TDLean.Constructive.Cx.psiW_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiW_loc

/-- info: 'TDLean.Constructive.Cx.Cps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cps

/-- info: 'TDLean.Constructive.Cx.Kps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kps

/-- info: 'TDLean.Constructive.Cx.cps_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cps_alg

/-- info: 'TDLean.Constructive.Cx.psiRE_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRE_bd0

/-- info: 'TDLean.Constructive.Cx.psiRE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRE_bd

/-- info: 'TDLean.Constructive.Cx.psiW_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiW_bd

/-- info: 'TDLean.Constructive.Cx.psiW_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiW_dec

/-- info: 'TDLean.Constructive.Cx.wPsi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsi
