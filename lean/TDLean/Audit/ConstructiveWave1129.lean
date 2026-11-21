/-
  TDLean.Audit.ConstructiveWave1129 -- axiom guards for: the explicit-formula meaning of the mesh sections and certified positivity for sections of size 3 and 4 (mesh_meaning, mesh_psd3, mesh_psd4); Move 16 H1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeshPSD

/-! ### W1129

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qM0_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM0_b

/-- info: 'TDLean.Constructive.Cx.qM1_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM1_b

/-- info: 'TDLean.Constructive.Cx.mshift_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mshift_lo

/-- info: 'TDLean.Constructive.Cx.mshift_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mshift_hi

/-- info: 'TDLean.Constructive.Cx.meshA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshA

/-- info: 'TDLean.Constructive.Cx.mesh_meaning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_meaning

/-- info: 'TDLean.Constructive.Cx.m3e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3e

/-- info: 'TDLean.Constructive.Cx.m3Lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3Lo

/-- info: 'TDLean.Constructive.Cx.m3Hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3Hi

/-- info: 'TDLean.Constructive.Cx.m3K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3K

/-- info: 'TDLean.Constructive.Cx.m3Rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3Rho

/-- info: 'TDLean.Constructive.Cx.mesh3S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh3S

/-- info: 'TDLean.Constructive.Cx.m3_l0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_l0

/-- info: 'TDLean.Constructive.Cx.m3_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_h0

/-- info: 'TDLean.Constructive.Cx.m3_b0l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b0l

/-- info: 'TDLean.Constructive.Cx.m3_b0h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b0h

/-- info: 'TDLean.Constructive.Cx.m3_l1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_l1

/-- info: 'TDLean.Constructive.Cx.m3_h1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_h1

/-- info: 'TDLean.Constructive.Cx.m3_b1l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b1l

/-- info: 'TDLean.Constructive.Cx.m3_b1h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b1h

/-- info: 'TDLean.Constructive.Cx.m3_l2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_l2

/-- info: 'TDLean.Constructive.Cx.m3_h2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_h2

/-- info: 'TDLean.Constructive.Cx.m3_b2l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b2l

/-- info: 'TDLean.Constructive.Cx.m3_b2h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_b2h

/-- info: 'TDLean.Constructive.Cx.m3_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_box

/-- info: 'TDLean.Constructive.Cx.m3_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m3_cert

/-- info: 'TDLean.Constructive.Cx.mesh3_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh3_shift

/-- info: 'TDLean.Constructive.Cx.mesh3_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh3_T

/-- info: 'TDLean.Constructive.Cx.mesh3_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh3_qf

/-- info: 'TDLean.Constructive.Cx.mesh_psd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_psd3

/-- info: 'TDLean.Constructive.Cx.mesh_psd3_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_psd3_list

/-- info: 'TDLean.Constructive.Cx.m4e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4e

/-- info: 'TDLean.Constructive.Cx.m4Lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4Lo

/-- info: 'TDLean.Constructive.Cx.m4Hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4Hi

/-- info: 'TDLean.Constructive.Cx.m4K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4K

/-- info: 'TDLean.Constructive.Cx.m4Rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4Rho

/-- info: 'TDLean.Constructive.Cx.mesh4S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh4S

/-- info: 'TDLean.Constructive.Cx.m4_l0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_l0

/-- info: 'TDLean.Constructive.Cx.m4_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_h0

/-- info: 'TDLean.Constructive.Cx.m4_b0l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b0l

/-- info: 'TDLean.Constructive.Cx.m4_b0h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b0h

/-- info: 'TDLean.Constructive.Cx.m4_l1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_l1

/-- info: 'TDLean.Constructive.Cx.m4_h1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_h1

/-- info: 'TDLean.Constructive.Cx.m4_b1l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b1l

/-- info: 'TDLean.Constructive.Cx.m4_b1h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b1h

/-- info: 'TDLean.Constructive.Cx.m4_l2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_l2

/-- info: 'TDLean.Constructive.Cx.m4_h2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_h2

/-- info: 'TDLean.Constructive.Cx.m4_b2l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b2l

/-- info: 'TDLean.Constructive.Cx.m4_b2h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b2h

/-- info: 'TDLean.Constructive.Cx.m4_l3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_l3

/-- info: 'TDLean.Constructive.Cx.m4_h3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_h3

/-- info: 'TDLean.Constructive.Cx.m4_b3l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b3l

/-- info: 'TDLean.Constructive.Cx.m4_b3h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_b3h

/-- info: 'TDLean.Constructive.Cx.m4_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_box

/-- info: 'TDLean.Constructive.Cx.m4_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_cert

/-- info: 'TDLean.Constructive.Cx.mesh4_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh4_shift

/-- info: 'TDLean.Constructive.Cx.mesh4_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh4_T

/-- info: 'TDLean.Constructive.Cx.mesh4_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh4_qf

/-- info: 'TDLean.Constructive.Cx.mesh_psd4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_psd4

/-- info: 'TDLean.Constructive.Cx.mesh_psd4_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_psd4_list
