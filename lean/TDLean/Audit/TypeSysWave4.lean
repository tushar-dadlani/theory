/-
  TDLean.Audit.TypeSysWave4 -- axiom guards for: TypeSys W4: exact canonicity with eta.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Eta

/-! ### TypeSys W4: exact canonicity with eta

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.conv_convE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_convE

/-- info: 'TDLean.TypeSys.hindley_rosen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.hindley_rosen

/-- info: 'TDLean.TypeSys.confl_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.confl_sub

/-- info: 'TDLean.TypeSys.comm_star' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.comm_star

/-- info: 'TDLean.TypeSys.lift_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lift_inj

/-- info: 'TDLean.TypeSys.lift_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lift_below

/-- info: 'TDLean.TypeSys.inst_var_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.inst_var_lift

/-- info: 'TDLean.TypeSys.estep_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.estep_lift

/-- info: 'TDLean.TypeSys.estep_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.estep_inst

/-- info: 'TDLean.TypeSys.estep_inst_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.estep_inst_arg

/-- info: 'TDLean.TypeSys.step_lift_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step_lift_inv

/-- info: 'TDLean.TypeSys.estep_lift_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.estep_lift_inv

/-- info: 'TDLean.TypeSys.eta_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.eta_local

/-- info: 'TDLean.TypeSys.er_Er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.er_Er

/-- info: 'TDLean.TypeSys.Er_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Er_step

/-- info: 'TDLean.TypeSys.Er_estep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Er_estep

/-- info: 'TDLean.TypeSys.er_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.er_inst

/-- info: 'TDLean.TypeSys.step_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step_er

/-- info: 'TDLean.TypeSys.estep_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.estep_er

/-- info: 'TDLean.TypeSys.be_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.be_comm

/-- info: 'TDLean.TypeSys.cr_er' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cr_er

/-- info: 'TDLean.TypeSys.convE_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.convE_join

/-- info: 'TDLean.TypeSys.reach_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.reach_nf

/-- info: 'TDLean.TypeSys.num_eta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_eta

/-- info: 'TDLean.TypeSys.convE_cnum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.convE_cnum

/-- info: 'TDLean.TypeSys.nfE_cnum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nfE_cnum

/-- info: 'TDLean.TypeSys.convE_num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.convE_num_inj

/-- info: 'TDLean.TypeSys.nat_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_exact

/-- info: 'TDLean.TypeSys.cnum_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cnum_typed

/-- info: 'TDLean.TypeSys.cnum_bn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cnum_bn

/-- info: 'TDLean.TypeSys.cnum_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cnum_inj

/-- info: 'TDLean.TypeSys.nat_canonical_bn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_canonical_bn

/-- info: 'TDLean.TypeSys.ned_beta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ned_beta

/-- info: 'TDLean.TypeSys.ned_eta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ned_eta

/-- info: 'TDLean.TypeSys.annot_not_cr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.annot_not_cr

