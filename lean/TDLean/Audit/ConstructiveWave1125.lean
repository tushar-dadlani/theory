/-
  TDLean.Audit.ConstructiveWave1125 -- axiom guards for: the fixed-mesh entries as spectral weights (meshW, spH_mesh_eq, qM_mesh); Move 16 H1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeshSpec

/-! ### W1125

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.meshL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshL

/-- info: 'TDLean.Constructive.Cx.mesh_ofR_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_ofR_add

/-- info: 'TDLean.Constructive.Cx.mesh_m2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_m2_alg

/-- info: 'TDLean.Constructive.Cx.meshW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshW

/-- info: 'TDLean.Constructive.Cx.mfr_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mfr_add

/-- info: 'TDLean.Constructive.Cx.mfr_addn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mfr_addn

/-- info: 'TDLean.Constructive.Cx.mexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mexp

/-- info: 'TDLean.Constructive.Cx.mexpn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mexpn

/-- info: 'TDLean.Constructive.Cx.shx_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shx_4

/-- info: 'TDLean.Constructive.Cx.shx_m4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shx_m4

/-- info: 'TDLean.Constructive.Cx.meshK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshK

/-- info: 'TDLean.Constructive.Cx.mesh_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_poly

/-- info: 'TDLean.Constructive.Cx.mesh_qsCos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_qsCos

/-- info: 'TDLean.Constructive.Cx.mesh_cos4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_cos4

/-- info: 'TDLean.Constructive.Cx.spH_mesh_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_mesh_eq

/-- info: 'TDLean.Constructive.Cx.qM_mesh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM_mesh
