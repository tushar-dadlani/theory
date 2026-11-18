/-
  TDLean.Audit.ConstructiveWave914 -- axiom guards for: closed forms of the prime and pole terms for spectral weights (spPrimeT, spPole); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecClosed1

/-! ### W914

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gwP_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwP_line

/-- info: 'TDLean.Constructive.Cx.spl_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spl_loc

/-- info: 'TDLean.Constructive.Cx.spl_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spl_dec

/-- info: 'TDLean.Constructive.Cx.spPrimeT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spPrimeT

/-- info: 'TDLean.Constructive.Cx.KnotLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KnotLe

/-- info: 'TDLean.Constructive.Cx.slJ_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slJ_pos

/-- info: 'TDLean.Constructive.Cx.sp_add_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_add_ge

/-- info: 'TDLean.Constructive.Cx.sp_sub_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_sub_ge

/-- info: 'TDLean.Constructive.Cx.sp_z3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_z3

/-- info: 'TDLean.Constructive.Cx.slGs_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slGs_zero

/-- info: 'TDLean.Constructive.Cx.sgnL_knot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgnL_knot

/-- info: 'TDLean.Constructive.Cx.spPrimeT_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spPrimeT_zero

/-- info: 'TDLean.Constructive.Cx.mneg_resp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mneg_resp'

/-- info: 'TDLean.Constructive.Cx.slJ_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slJ_resp

/-- info: 'TDLean.Constructive.Cx.slGs_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slGs_resp

/-- info: 'TDLean.Constructive.Cx.sgnL_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgnL_resp

/-- info: 'TDLean.Constructive.Cx.sp_int0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_int0_alg

/-- info: 'TDLean.Constructive.Cx.spc_e0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spc_e0

/-- info: 'TDLean.Constructive.Cx.spInt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spInt0

/-- info: 'TDLean.Constructive.Cx.spChP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spChP

/-- info: 'TDLean.Constructive.Cx.spChM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spChM

/-- info: 'TDLean.Constructive.Cx.spM0q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0q

/-- info: 'TDLean.Constructive.Cx.spM0_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0_q

/-- info: 'TDLean.Constructive.Cx.sp_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_c0

/-- info: 'TDLean.Constructive.Cx.sp_frz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_frz

/-- info: 'TDLean.Constructive.Cx.sp_frz'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_frz'

/-- info: 'TDLean.Constructive.Cx.spX_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spX_zp

/-- info: 'TDLean.Constructive.Cx.sp_mlneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_mlneg

/-- info: 'TDLean.Constructive.Cx.sp_mlneg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_mlneg'

/-- info: 'TDLean.Constructive.Cx.spX_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spX_zm

/-- info: 'TDLean.Constructive.Cx.spXs_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs_zp

/-- info: 'TDLean.Constructive.Cx.spXs_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs_zm

/-- info: 'TDLean.Constructive.Cx.sp_div4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_div4

/-- info: 'TDLean.Constructive.Cx.sp_z4q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_z4q

/-- info: 'TDLean.Constructive.Cx.adW_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_c0

/-- info: 'TDLean.Constructive.Cx.adW_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_c1

/-- info: 'TDLean.Constructive.Cx.spH_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_zp

/-- info: 'TDLean.Constructive.Cx.spH_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_zm

/-- info: 'TDLean.Constructive.Cx.spPole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spPole
