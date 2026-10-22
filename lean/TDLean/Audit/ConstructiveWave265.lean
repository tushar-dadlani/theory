/-
  TDLean.Audit.ConstructiveWave265 -- axiom guards for: Constructive ladder --
  Taylor data for xi at any centre and a lower bound at Re s = 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiTaylor

/-- info: 'TDLean.Constructive.Cx.ball_of_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_of_near

/-- info: 'TDLean.Constructive.Cx.ds_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds_le4

/-- info: 'TDLean.Constructive.Cx.db_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_le4

/-- info: 'TDLean.Constructive.Cx.xi_uc_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_uc_ds

/-- info: 'TDLean.Constructive.Cx.xi_bd_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_bd_ds

/-- info: 'TDLean.Constructive.Cx.qpw_one1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_one1

/-- info: 'TDLean.Constructive.Cx.tb_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_gen

/-- info: 'TDLean.Constructive.Cx.xTc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xTc_bd

/-- info: 'TDLean.Constructive.Cx.xi_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_rep

/-- info: 'TDLean.Constructive.Cx.cR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cR_le

/-- info: 'TDLean.Constructive.Cx.wR_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wR_FD

/-- info: 'TDLean.Constructive.Cx.re_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_sq_le

/-- info: 'TDLean.Constructive.Cx.kprod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kprod

/-- info: 'TDLean.Constructive.Cx.inv_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_mul_eqv

/-- info: 'TDLean.Constructive.Cx.KRt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KRt

/-- info: 'TDLean.Constructive.Cx.one_mul_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_mul_q

/-- info: 'TDLean.Constructive.Cx.KRt_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KRt_eqv

/-- info: 'TDLean.Constructive.Cx.poly_R_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_R_low

/-- info: 'TDLean.Constructive.Cx.normSq_half_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_half_low

/-- info: 'TDLean.Constructive.Cx.xi_right_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_right_low

/-- info: 'TDLean.Constructive.Cx.xi_right_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_right_norm
