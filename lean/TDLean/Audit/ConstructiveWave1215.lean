/-
  TDLean.Audit.ConstructiveWave1215 -- axiom guards for: the heat-flow deformation H_t of Ξ in moment form and H_0 = Ξ(z/2)/8 (Hdb, dbn_H0); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNDef

/-! ### W1215

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WBd

/-- info: 'TDLean.Constructive.Cx.dbCo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbCo

/-- info: 'TDLean.Constructive.Cx.dbV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbV

/-- info: 'TDLean.Constructive.Cx.dbd_qpw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_qpw

/-- info: 'TDLean.Constructive.Cx.dbd_qle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_qle

/-- info: 'TDLean.Constructive.Cx.dbd_pow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_pow_bd

/-- info: 'TDLean.Constructive.Cx.dbCo_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbCo_nonneg

/-- info: 'TDLean.Constructive.Cx.dbd_q3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_q3

/-- info: 'TDLean.Constructive.Cx.dbV_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbV_term_bd

/-- info: 'TDLean.Constructive.Cx.dbd_dsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_dsum_le

/-- info: 'TDLean.Constructive.Cx.dbd_succ_le_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_succ_le_two_pow

/-- info: 'TDLean.Constructive.Cx.dbV_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbV_bd

/-- info: 'TDLean.Constructive.Cx.hdA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdA

/-- info: 'TDLean.Constructive.Cx.dbA_q_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbA_q_nonneg

/-- info: 'TDLean.Constructive.Cx.dbA_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbA_nonneg

/-- info: 'TDLean.Constructive.Cx.dbTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbTerm

/-- info: 'TDLean.Constructive.Cx.hdK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdK

/-- info: 'TDLean.Constructive.Cx.dbd_q16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_q16

/-- info: 'TDLean.Constructive.Cx.dbTerm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbTerm_bd

/-- info: 'TDLean.Constructive.Cx.hdF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdF

/-- info: 'TDLean.Constructive.Cx.dbV_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbV_respects

/-- info: 'TDLean.Constructive.Cx.hdF_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdF_congr

/-- info: 'TDLean.Constructive.Cx.dbHw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbHw

/-- info: 'TDLean.Constructive.Cx.dbHw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbHw_bd

/-- info: 'TDLean.Constructive.Cx.Hdb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hdb

/-- info: 'TDLean.Constructive.Cx.dbd_hw0_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_hw0_zero

/-- info: 'TDLean.Constructive.Cx.dbd_dsum_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_dsum_head

/-- info: 'TDLean.Constructive.Cx.dbd_ofRq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_ofRq

/-- info: 'TDLean.Constructive.Cx.dbd_co0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_co0

/-- info: 'TDLean.Constructive.Cx.dbV_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbV_zero

/-- info: 'TDLean.Constructive.Cx.dbQ4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbQ4

/-- info: 'TDLean.Constructive.Cx.dbd_term0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_term0

/-- info: 'TDLean.Constructive.Cx.dbd_inv_anti' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_inv_anti

/-- info: 'TDLean.Constructive.Cx.dbd_q4_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_q4_bd

/-- info: 'TDLean.Constructive.Cx.dbn_F0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_F0

/-- info: 'TDLean.Constructive.Cx.dbn_H0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_H0
