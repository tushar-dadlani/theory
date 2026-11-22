/-
  TDLean.Audit.ConstructiveWave1294 -- axiom guards for: progression bound for the averaged prime sum (fam_ES_le); Move 21 family track

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFamSum

/-! ### W1294

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.famRS_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famRS_mono

/-- info: 'TDLean.Constructive.Cx.famRS_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famRS_add

/-- info: 'TDLean.Constructive.Cx.famRS_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famRS_cmul

/-- info: 'TDLean.Constructive.Cx.famRS_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famRS_nn

/-- info: 'TDLean.Constructive.Cx.famSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famSq

/-- info: 'TDLean.Constructive.Cx.famSq_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famSq_sq

/-- info: 'TDLean.Constructive.Cx.fam_nh_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_nh_sq

/-- info: 'TDLean.Constructive.Cx.fam_nh_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_nh_tele

/-- info: 'TDLean.Constructive.Cx.fam_nh0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_nh0

/-- info: 'TDLean.Constructive.Cx.fam_sum_nh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_sum_nh

/-- info: 'TDLean.Constructive.Cx.famNh_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famNh_anti

/-- info: 'TDLean.Constructive.Cx.famInd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famInd

/-- info: 'TDLean.Constructive.Cx.famInd_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famInd_nn

/-- info: 'TDLean.Constructive.Cx.fam_mod_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_mod_step

/-- info: 'TDLean.Constructive.Cx.fam_mq_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_mq_succ

/-- info: 'TDLean.Constructive.Cx.fam_prog_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_prog_core

/-- info: 'TDLean.Constructive.Cx.fam_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_prog

/-- info: 'TDLean.Constructive.Cx.fam_mod1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_mod1

/-- info: 'TDLean.Constructive.Cx.fam_cf_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_cf_abs

/-- info: 'TDLean.Constructive.Cx.fam_ew_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_ew_le

/-- info: 'TDLean.Constructive.Cx.fam_ES_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_ES_le
