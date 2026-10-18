/-
  TDLean.Audit.ConstructiveWave77 -- axiom guards for: Constructive ladder --
  the setting of the Cauchy integral formula: geometry and integrands.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCauchy

/-! ### Constructive ladder -- `‖e(t)‖ ≥ 1`; `‖γ(t) − z‖ ≥ r/2`; segments in the disk;
integrand moduli

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.one_le_norm_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_norm_ee

/-- info: 'TDLean.Constructive.Cx.norm_circ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_circ_le

/-- info: 'TDLean.Constructive.Cx.norm_circ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_circ_ge

/-- info: 'TDLean.Constructive.Cx.circ_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_apart

/-- info: 'TDLean.Constructive.Cx.normW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normW

/-- info: 'TDLean.Constructive.Cx.z_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z_mem

/-- info: 'TDLean.Constructive.Cx.seg_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_mem

/-- info: 'TDLean.Constructive.Cx.circ_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_mem

/-- info: 'TDLean.Constructive.Cx.DS_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DS_shift

/-- info: 'TDLean.Constructive.Cx.uc_of_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_of_lip

/-- info: 'TDLean.Constructive.Cx.lip_cpath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_cpath

/-- info: 'TDLean.Constructive.Cx.lip_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_W

/-- info: 'TDLean.Constructive.Cx.lip_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_seg

/-- info: 'TDLean.Constructive.Cx.lip_dpath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_dpath

/-- info: 'TDLean.Constructive.Cx.ucA_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucA_ex

/-- info: 'TDLean.Constructive.Cx.ucB_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucB_ex
