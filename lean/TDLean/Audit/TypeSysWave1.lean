/-
  TDLean.Audit.TypeSysWave1 -- axiom guards for: TypeSys W1: System F consistent and Type:Type inconsistent, in one set of PTS rules.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Church
import TDLean.TypeSys.Hurkens
import TDLean.TypeSys.Pts
import TDLean.TypeSys.SystemF

/-! ### TypeSys W1: System F consistent and Type:Type inconsistent, in one set of PTS rules

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.Tm.beq_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Tm.beq_sound

/-- info: 'TDLean.TypeSys.Tm.lift_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Tm.lift_lift

/-- info: 'TDLean.TypeSys.nf_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nf_conv

/-- info: 'TDLean.TypeSys.conv_of_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_of_nf

/-- info: 'TDLean.TypeSys.sort_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sort_ok

/-- info: 'TDLean.TypeSys.var_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.var_ok

/-- info: 'TDLean.TypeSys.infer_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.infer_sound

/-- info: 'TDLean.TypeSys.checks_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.checks_sound

/-- info: 'TDLean.TypeSys.Tm.lift_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Tm.lift_inst

/-- info: 'TDLean.TypeSys.Tm.inst_lift_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Tm.inst_lift_comm

/-- info: 'TDLean.TypeSys.Tm.inst_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Tm.inst_inst

/-- info: 'TDLean.TypeSys.par_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.par_inst

/-- info: 'TDLean.TypeSys.par_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.par_triangle

/-- info: 'TDLean.TypeSys.par_confl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.par_confl

/-- info: 'TDLean.TypeSys.conv_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_join

/-- info: 'TDLean.TypeSys.ty_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ty_inst

/-- info: 'TDLean.TypeSys.sh_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sh_conv

/-- info: 'TDLean.TypeSys.ev_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ev_inst

/-- info: 'TDLean.TypeSys.lam2_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_main

/-- info: 'TDLean.TypeSys.lam2_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_consistent

/-- info: 'TDLean.TypeSys.hk_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.hk_check

/-- info: 'TDLean.TypeSys.lamStar_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamStar_bot

/-- info: 'TDLean.TypeSys.lamStar_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamStar_all

/-- info: 'TDLean.TypeSys.one_axiom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.one_axiom

