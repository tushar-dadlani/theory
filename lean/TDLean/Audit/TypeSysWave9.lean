/-
  TDLean.Audit.TypeSysWave9 -- axiom guards for: TypeSys W9: strong normalisation, subject reduction and canonicity for lambda P2 with nat.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.NatCanon
import TDLean.TypeSys.NatSn
import TDLean.TypeSys.NatSubred

/-! ### TypeSys W9: strong normalisation, subject reduction and canonicity for lambda P2 with nat

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.PN.SN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.SN

/-- info: 'TDLean.TypeSys.PN.sn_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.sn_succ

/-- info: 'TDLean.TypeSys.PN.sn_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.sn_acc

/-- info: 'TDLean.TypeSys.PN.rec_cand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.rec_cand

/-- info: 'TDLean.TypeSys.PN.ip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ip

/-- info: 'TDLean.TypeSys.PN.ip_cand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ip_cand

/-- info: 'TDLean.TypeSys.PN.ip_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ip_inst

/-- info: 'TDLean.TypeSys.PN.ip_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.ip_conv

/-- info: 'TDLean.TypeSys.PN.fundP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.fundP

/-- info: 'TDLean.TypeSys.PN.lamPN_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.lamPN_sn

/-- info: 'TDLean.TypeSys.PN.step_lift_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.step_lift_inv

/-- info: 'TDLean.TypeSys.PN.thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.thin

/-- info: 'TDLean.TypeSys.PN.der_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.der_subst

/-- info: 'TDLean.TypeSys.PN.der_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.der_valid

/-- info: 'TDLean.TypeSys.PN.gen_nrec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.gen_nrec

/-- info: 'TDLean.TypeSys.PN.pi_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.pi_inj

/-- info: 'TDLean.TypeSys.PN.der_ty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.der_ty

/-- info: 'TDLean.TypeSys.PN.subred_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.subred_ctx

/-- info: 'TDLean.TypeSys.PN.subred_pts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.subred_pts

/-- info: 'TDLean.TypeSys.PN.subred_pts_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.subred_pts_star

/-- info: 'TDLean.TypeSys.PN.lamPN_rl00' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.lamPN_rl00

/-- info: 'TDLean.TypeSys.PN.step?_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.step?_none

/-- info: 'TDLean.TypeSys.PN.conv_pi_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.conv_pi_nat

/-- info: 'TDLean.TypeSys.PN.nf_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.nf_closed

/-- info: 'TDLean.TypeSys.PN.nat_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.nat_canonical

/-- info: 'TDLean.TypeSys.PN.nat_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PN.nat_exact

