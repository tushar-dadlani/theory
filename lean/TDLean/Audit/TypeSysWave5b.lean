/-
  TDLean.Audit.TypeSysWave5b -- axiom guards for: TypeSys W5b: strong normalisation of System F.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Sn

/-! ### TypeSys W5b: strong normalisation of System F

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.SN.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.SN.step

/-- info: 'TDLean.TypeSys.sn_app_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_app_l

/-- info: 'TDLean.TypeSys.sn_pi_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_pi_l

/-- info: 'TDLean.TypeSys.sn_of_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_of_inst

/-- info: 'TDLean.TypeSys.sn_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_pi

/-- info: 'TDLean.TypeSys.cand_SN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cand_SN

/-- info: 'TDLean.TypeSys.cand_var' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cand_var

/-- info: 'TDLean.TypeSys.cand_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.cand_ext

/-- info: 'TDLean.TypeSys.interp_star' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_star

/-- info: 'TDLean.TypeSys.interp_arr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_arr

/-- info: 'TDLean.TypeSys.interp_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_ext

/-- info: 'TDLean.TypeSys.interp_cand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_cand

/-- info: 'TDLean.TypeSys.interp_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_lift

/-- info: 'TDLean.TypeSys.interp_lift1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_lift1

/-- info: 'TDLean.TypeSys.isStar_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.isStar_inst

/-- info: 'TDLean.TypeSys.interp_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_inst

/-- info: 'TDLean.TypeSys.interp_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.interp_mask

/-- info: 'TDLean.TypeSys.sub_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sub_id

/-- info: 'TDLean.TypeSys.sub_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sub_lift

/-- info: 'TDLean.TypeSys.sub_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sub_inst

/-- info: 'TDLean.TypeSys.abs_lemma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.abs_lemma

/-- info: 'TDLean.TypeSys.fund' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.fund

/-- info: 'TDLean.TypeSys.adeq_var' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.adeq_var

/-- info: 'TDLean.TypeSys.lam2_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_sn

/-- info: 'TDLean.TypeSys.lam2_wn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_wn

/-- info: 'TDLean.TypeSys.nat_all_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_all_canonical

/-- info: 'TDLean.TypeSys.nat_all_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_all_exact

