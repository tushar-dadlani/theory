/-
  TDLean.Audit.ConstructiveWave1213 -- axiom guards for: super-geometric bound on the Newman moments of Ξ (dbm_sg, dbM); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNMom

/-! ### W1213

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbm_fact_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_fact_le

/-- info: 'TDLean.Constructive.Cx.dbm_le_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_le_two_pow

/-- info: 'TDLean.Constructive.Cx.dbm_jbA_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_jbA_le

/-- info: 'TDLean.Constructive.Cx.dbm_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_main

/-- info: 'TDLean.Constructive.Cx.dbmS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmS

/-- info: 'TDLean.Constructive.Cx.dbmS_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmS_le

/-- info: 'TDLean.Constructive.Cx.dbmC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmC

/-- info: 'TDLean.Constructive.Cx.dbm_sg_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_sg_nat

/-- info: 'TDLean.Constructive.Cx.dbm_qle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_qle

/-- info: 'TDLean.Constructive.Cx.dbm_sg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_sg

/-- info: 'TDLean.Constructive.Cx.dbm_inv_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_inv_q

/-- info: 'TDLean.Constructive.Cx.dbm_b_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_b_nonneg

/-- info: 'TDLean.Constructive.Cx.dbM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbM

/-- info: 'TDLean.Constructive.Cx.dbM_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbM_nonneg
