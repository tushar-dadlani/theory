/-
  TDLean.Audit.TypeSysWave6 -- axiom guards for: TypeSys W6: internal induction (Frege numbers in lambda P2).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Frege
import TDLean.TypeSys.LamP2

/-! ### TypeSys W6: internal induction (Frege numbers in lambda P2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.der_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.der_mono

/-- info: 'TDLean.TypeSys.lam2_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_le

/-- info: 'TDLean.TypeSys.indPrin_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.indPrin_check

/-- info: 'TDLean.TypeSys.ind0_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ind0_check

/-- info: 'TDLean.TypeSys.indS_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.indS_check

/-- info: 'TDLean.TypeSys.addZero_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.addZero_check

/-- info: 'TDLean.TypeSys.cl_IndT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cl_IndT

/-- info: 'TDLean.TypeSys.indS_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.indS_der

/-- info: 'TDLean.TypeSys.IndT_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.IndT_der

/-- info: 'TDLean.TypeSys.IndT_num_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.IndT_num_der

/-- info: 'TDLean.TypeSys.num_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_ind

/-- info: 'TDLean.TypeSys.addZero_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.addZero_not_conv

/-- info: 'TDLean.TypeSys.lamP2_ax' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamP2_ax

/-- info: 'TDLean.TypeSys.lamP2_rl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamP2_rl

/-- info: 'TDLean.TypeSys.ck_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_kind

/-- info: 'TDLean.TypeSys.ck_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_tag

/-- info: 'TDLean.TypeSys.evP_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.evP_ext

/-- info: 'TDLean.TypeSys.evP_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.evP_mask

/-- info: 'TDLean.TypeSys.evP_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.evP_lift

/-- info: 'TDLean.TypeSys.ck_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_lift

/-- info: 'TDLean.TypeSys.ck_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_inst

/-- info: 'TDLean.TypeSys.isKind_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.isKind_inst

/-- info: 'TDLean.TypeSys.evP_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.evP_inst

/-- info: 'TDLean.TypeSys.ck_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_par

/-- info: 'TDLean.TypeSys.ck_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_star

/-- info: 'TDLean.TypeSys.ck_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ck_conv

/-- info: 'TDLean.TypeSys.srt1_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.srt1_conv

/-- info: 'TDLean.TypeSys.shapeP_sort' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.shapeP_sort

/-- info: 'TDLean.TypeSys.lamP2_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamP2_main

/-- info: 'TDLean.TypeSys.lamP2_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamP2_consistent

