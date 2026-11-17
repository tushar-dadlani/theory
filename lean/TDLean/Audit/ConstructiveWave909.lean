/-
  TDLean.Audit.ConstructiveWave909 -- axiom guards for: admissible weights and strip decay of spectral weights (AdmW, spec_decay, Spec.adm); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecDecay

/-! ### W909

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.AdmW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.AdmW

/-- info: 'TDLean.Constructive.Cx.spEB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spEB

/-- info: 'TDLean.Constructive.Cx.sp_exp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_exp_le

/-- info: 'TDLean.Constructive.Cx.sp_re_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_re_pos

/-- info: 'TDLean.Constructive.Cx.sp_re_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_re_neg

/-- info: 'TDLean.Constructive.Cx.sp_ly_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_ly_le

/-- info: 'TDLean.Constructive.Cx.spX_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spX_bd

/-- info: 'TDLean.Constructive.Cx.spXB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXB

/-- info: 'TDLean.Constructive.Cx.spMB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spMB

/-- info: 'TDLean.Constructive.Cx.spXs_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs_bd

/-- info: 'TDLean.Constructive.Cx.spM0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0_bd

/-- info: 'TDLean.Constructive.Cx.spq2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spq2

/-- info: 'TDLean.Constructive.Cx.Spec.KS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec.KS

/-- info: 'TDLean.Constructive.Cx.spec_z4_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spec_z4_bd

/-- info: 'TDLean.Constructive.Cx.Spec.B2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec.B2

/-- info: 'TDLean.Constructive.Cx.Spec.CH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec.CH

/-- info: 'TDLean.Constructive.Cx.sp_x2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x2_le

/-- info: 'TDLean.Constructive.Cx.sp_x2_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x2_nn

/-- info: 'TDLean.Constructive.Cx.spec_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spec_far

/-- info: 'TDLean.Constructive.Cx.spec_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spec_near

/-- info: 'TDLean.Constructive.Cx.spec_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spec_decay

/-- info: 'TDLean.Constructive.Cx.Spec.adm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec.adm
