/-
  TDLean.Audit.ConstructiveWave218 -- axiom guards for: Constructive ladder --
  log(1-v) as an explicit polynomial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogPoly

/-- info: 'TDLean.Constructive.Cx.lp_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_mul

/-- info: 'TDLean.Constructive.Cx.lp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_neg

/-- info: 'TDLean.Constructive.Cx.lp_negm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_negm

/-- info: 'TDLean.Constructive.Cx.lp_ph1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_ph1

/-- info: 'TDLean.Constructive.Cx.lp_ph2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_ph2

/-- info: 'TDLean.Constructive.Cx.lp_geo1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_geo1

/-- info: 'TDLean.Constructive.Cx.lp_geo2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_geo2

/-- info: 'TDLean.Constructive.Cx.lp_geo0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_geo0

/-- info: 'TDLean.Constructive.Cx.lp_z0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_z0

/-- info: 'TDLean.Constructive.Cx.lp_f0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_f0

/-- info: 'TDLean.Constructive.Cx.lp_negone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_negone

/-- info: 'TDLean.Constructive.Cx.lp_cnst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_cnst

/-- info: 'TDLean.Constructive.Cx.lp_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_re

/-- info: 'TDLean.Constructive.Cx.lp_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_im

/-- info: 'TDLean.Constructive.Cx.lq_mul_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_mul_eqv

/-- info: 'TDLean.Constructive.Cx.mq_add_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_add_eqv

/-- info: 'TDLean.Constructive.Cx.lq_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_one_le

/-- info: 'TDLean.Constructive.Cx.pow_D2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_D2

/-- info: 'TDLean.Constructive.Cx.ofR_mq_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mq_succ

/-- info: 'TDLean.Constructive.Cx.one_mq1_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_mq1_eqv

/-- info: 'TDLean.Constructive.Cx.pow_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_hasD

/-- info: 'TDLean.Constructive.Cx.lS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS

/-- info: 'TDLean.Constructive.Cx.lSd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lSd

/-- info: 'TDLean.Constructive.Cx.norm_neg_invSucc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_neg_invSucc_le

/-- info: 'TDLean.Constructive.Cx.norm_neg_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_neg_one_le

/-- info: 'TDLean.Constructive.Cx.lS_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_hasD

/-- info: 'TDLean.Constructive.Cx.lq_zero_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_zero_le

/-- info: 'TDLean.Constructive.Cx.two_pow_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_pow_add

/-- info: 'TDLean.Constructive.Cx.lS_D2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_D2

/-- info: 'TDLean.Constructive.Cx.lSd_D2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lSd_D2

/-- info: 'TDLean.Constructive.Cx.lS_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_geo

/-- info: 'TDLean.Constructive.Cx.lPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi

/-- info: 'TDLean.Constructive.Cx.lPhi_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi_hasD

/-- info: 'TDLean.Constructive.Cx.lS_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_respects

/-- info: 'TDLean.Constructive.Cx.lPhi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi_respects

/-- info: 'TDLean.Constructive.Cx.lS_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_zero

/-- info: 'TDLean.Constructive.Cx.lp_nz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_nz

/-- info: 'TDLean.Constructive.Cx.lPhi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi_zero

/-- info: 'TDLean.Constructive.Cx.hasDerivOn_of_D2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivOn_of_D2

/-- info: 'TDLean.Constructive.Cx.along' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.along

/-- info: 'TDLean.Constructive.Cx.line_reG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_reG

/-- info: 'TDLean.Constructive.Cx.line_imG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_imG

/-- info: 'TDLean.Constructive.Cx.lS_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_small

/-- info: 'TDLean.Constructive.Cx.lS_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_bd

/-- info: 'TDLean.Constructive.Cx.lPhi_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi_err
