/-
  TDLean.Audit.TypeSysWave10 -- axiom guards for: TypeSys W10: large elimination for nat, a realizability model, and 0 = 1 refuted inside and outside.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.LargeInd
import TDLean.TypeSys.LargeModel
import TDLean.TypeSys.LargeShape
import TDLean.TypeSys.LargeSyn
import TDLean.TypeSys.LargeTy
import TDLean.TypeSys.NatEmb

/-! ### TypeSys W10: large elimination for nat, a realizability model, and 0 = 1 refuted inside and outside

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.PL.conv_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.conv_join

/-- info: 'TDLean.TypeSys.PL.num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.num_inj

/-- info: 'TDLean.TypeSys.PL.par_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.par_triangle

/-- info: 'TDLean.TypeSys.PL.Der' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Der

/-- info: 'TDLean.TypeSys.PL.infer_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.infer_sound

/-- info: 'TDLean.TypeSys.PL.checks_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.checks_sound

/-- info: 'TDLean.TypeSys.PL.lamPL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.lamPL

/-- info: 'TDLean.TypeSys.PL.conv_zero_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.conv_zero_succ

/-- info: 'TDLean.TypeSys.PL.succ_conv_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.succ_conv_inj

/-- info: 'TDLean.TypeSys.PL.sub_inst_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.sub_inst_g

/-- info: 'TDLean.TypeSys.PL.sub_inst_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.sub_inst_comm

/-- info: 'TDLean.TypeSys.PL.conv_sub_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.conv_sub_pt

/-- info: 'TDLean.TypeSys.PL.ck_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ck_par

/-- info: 'TDLean.TypeSys.PL.lamPL_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.lamPL_shape

/-- info: 'TDLean.TypeSys.PL.ip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip

/-- info: 'TDLean.TypeSys.PL.ip_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_closed

/-- info: 'TDLean.TypeSys.PL.ip_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_eq

/-- info: 'TDLean.TypeSys.PL.ip_mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_mask

/-- info: 'TDLean.TypeSys.PL.ip_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_lift

/-- info: 'TDLean.TypeSys.PL.ip_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_inst

/-- info: 'TDLean.TypeSys.PL.ip_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_par

/-- info: 'TDLean.TypeSys.PL.ip_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.ip_conv

/-- info: 'TDLean.TypeSys.PL.fundL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.fundL

/-- info: 'TDLean.TypeSys.PL.lamPL_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.lamPL_consistent

/-- info: 'TDLean.TypeSys.PL.zns_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.zns_check

/-- info: 'TDLean.TypeSys.PL.succInj_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.succInj_check

/-- info: 'TDLean.TypeSys.PL.zns_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.zns_der

/-- info: 'TDLean.TypeSys.PL.succInj_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.succInj_der

/-- info: 'TDLean.TypeSys.PL.zero_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.zero_ne_one

/-- info: 'TDLean.TypeSys.PN.emb_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.emb_inst

/-- info: 'TDLean.TypeSys.PN.emb_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.emb_der

/-- info: 'TDLean.TypeSys.PN.zero_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.zero_ne_one

