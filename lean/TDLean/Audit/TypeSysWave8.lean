/-
  TDLean.Audit.TypeSysWave8 -- axiom guards for: TypeSys W8: a primitive Nat with a dependent recursor in lambda P2; induction internal for every number, and the system consistent.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.NatCons
import TDLean.TypeSys.NatInd
import TDLean.TypeSys.NatSyn
import TDLean.TypeSys.NatTy

/-! ### TypeSys W8: a primitive Nat with a dependent recursor in lambda P2; induction internal for every number, and the system consistent

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.PN.Tm.lift_fuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.Tm.lift_fuse

/-- info: 'TDLean.TypeSys.PN.Tm.lift_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.Tm.lift_inst

/-- info: 'TDLean.TypeSys.PN.Tm.inst_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.Tm.inst_inst

/-- info: 'TDLean.TypeSys.PN.par_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.par_lift

/-- info: 'TDLean.TypeSys.PN.par_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.par_inst

/-- info: 'TDLean.TypeSys.PN.dev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.dev

/-- info: 'TDLean.TypeSys.PN.par_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.par_triangle

/-- info: 'TDLean.TypeSys.PN.par_confl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.par_confl

/-- info: 'TDLean.TypeSys.PN.conv_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.conv_join

/-- info: 'TDLean.TypeSys.PN.num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.num_inj

/-- info: 'TDLean.TypeSys.PN.Der' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.Der

/-- info: 'TDLean.TypeSys.PN.stepT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.stepT

/-- info: 'TDLean.TypeSys.PN.step?_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.step?_sound

/-- info: 'TDLean.TypeSys.PN.nf_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.nf_conv

/-- info: 'TDLean.TypeSys.PN.chkWith_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.chkWith_ok

/-- info: 'TDLean.TypeSys.PN.infer_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.infer_sound

/-- info: 'TDLean.TypeSys.PN.checks_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.checks_sound

/-- info: 'TDLean.TypeSys.PN.lamPN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.lamPN

/-- info: 'TDLean.TypeSys.PN.ind_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ind_check

/-- info: 'TDLean.TypeSys.PN.indAll_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.indAll_check

/-- info: 'TDLean.TypeSys.PN.add_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.add_check

/-- info: 'TDLean.TypeSys.PN.addZero_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.addZero_check

/-- info: 'TDLean.TypeSys.PN.ind_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ind_der

/-- info: 'TDLean.TypeSys.PN.indAll_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.indAll_der

/-- info: 'TDLean.TypeSys.PN.addZero_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.addZero_der

/-- info: 'TDLean.TypeSys.PN.addRec_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.addRec_conv

/-- info: 'TDLean.TypeSys.PN.add_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.add_conv

/-- info: 'TDLean.TypeSys.PN.CK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.CK

/-- info: 'TDLean.TypeSys.PN.evP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.evP

/-- info: 'TDLean.TypeSys.PN.evP_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.evP_lift

/-- info: 'TDLean.TypeSys.PN.evP_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.evP_inst

/-- info: 'TDLean.TypeSys.PN.ck_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ck_par

/-- info: 'TDLean.TypeSys.PN.ck_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ck_conv

/-- info: 'TDLean.TypeSys.PN.lamPN_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.lamPN_main

/-- info: 'TDLean.TypeSys.PN.lamPN_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.lamPN_consistent

/-- info: 'TDLean.TypeSys.PN.internal_induction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.internal_induction

