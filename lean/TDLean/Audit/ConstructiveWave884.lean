/-
  TDLean.Audit.ConstructiveWave884 -- axiom guards for: tools for enclosing Euler s constant: symbolic exp Taylor bounds and log comparisons (gam_close, tay_le_exp, exp_le_tay); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEulerEnc

/-! ### W884

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.ge_of_all_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ge_of_all_sub

/-- info: 'TDLean.Constructive.Cx.phi_zero_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_zero_one

/-- info: 'TDLean.Constructive.Cx.cterm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_one

/-- info: 'TDLean.Constructive.Cx.gamS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gamS

/-- info: 'TDLean.Constructive.Cx.dsum_cterm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_cterm_one

/-- info: 'TDLean.Constructive.Cx.gN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gN

/-- info: 'TDLean.Constructive.Cx.gamS_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gamS_eqv

/-- info: 'TDLean.Constructive.Cx.gam_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_close

/-- info: 'TDLean.Constructive.Cx.ga_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_up

/-- info: 'TDLean.Constructive.Cx.ga_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_dn

/-- info: 'TDLean.Constructive.Cx.tay_mono'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tay_mono'

/-- info: 'TDLean.Constructive.Cx.two_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_inv_le

/-- info: 'TDLean.Constructive.Cx.tm_halve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_halve

/-- info: 'TDLean.Constructive.Cx.tay_tail2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tay_tail2

/-- info: 'TDLean.Constructive.Cx.exp_le_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_le_tay

/-- info: 'TDLean.Constructive.Cx.tay_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tay_le_exp

/-- info: 'TDLean.Constructive.Cx.expDen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expDen

/-- info: 'TDLean.Constructive.Cx.expNum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expNum

/-- info: 'TDLean.Constructive.Cx.expDen_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expDen_pos

/-- info: 'TDLean.Constructive.Cx.tm_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_inv

/-- info: 'TDLean.Constructive.Cx.tay_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tay_inv

/-- info: 'TDLean.Constructive.Cx.exp_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inv_le

/-- info: 'TDLean.Constructive.Cx.exp_inv_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inv_ge

/-- info: 'TDLean.Constructive.Cx.exp_lnat3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lnat3

/-- info: 'TDLean.Constructive.Cx.ofQ_mul_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_mul_eqv

/-- info: 'TDLean.Constructive.Cx.lnat_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_lin

/-- info: 'TDLean.Constructive.Cx.lnat_lin_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_lin_ge

/-- info: 'TDLean.Constructive.Cx.lnat_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_sub_le

/-- info: 'TDLean.Constructive.Cx.rearr_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rearr_up

/-- info: 'TDLean.Constructive.Cx.rearr_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rearr_lo

/-- info: 'TDLean.Constructive.Cx.rtele_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rtele_dn

/-- info: 'TDLean.Constructive.Cx.rtele_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rtele_up

/-- info: 'TDLean.Constructive.Cx.num_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_up

/-- info: 'TDLean.Constructive.Cx.num_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_lo
