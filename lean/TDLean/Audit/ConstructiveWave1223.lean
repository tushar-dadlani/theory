/-
  TDLean.Audit.ConstructiveWave1223 -- axiom guards for: the model polynomial of H_0 in w = z² and its tail with a fixed constant (dbmL, dbt_H0); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNModel

/-! ### W1223

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbm_num_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_num_mul

/-- info: 'TDLean.Constructive.Cx.dbm_liPq_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_liPq_pos

/-- info: 'TDLean.Constructive.Cx.dbm_tm_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_tm_pos

/-- info: 'TDLean.Constructive.Cx.dbm_jb_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_jb_eq

/-- info: 'TDLean.Constructive.Cx.dbm_lead_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_lead_pos

/-- info: 'TDLean.Constructive.Cx.dbmA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmA

/-- info: 'TDLean.Constructive.Cx.dbmW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmW

/-- info: 'TDLean.Constructive.Cx.dbm_cI2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_cI2

/-- info: 'TDLean.Constructive.Cx.dbm_zz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_zz

/-- info: 'TDLean.Constructive.Cx.dbm_pm1sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_pm1sq

/-- info: 'TDLean.Constructive.Cx.dbmK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmK

/-- info: 'TDLean.Constructive.Cx.dbm_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_ofR_mul

/-- info: 'TDLean.Constructive.Cx.dbmK_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmK_inv

/-- info: 'TDLean.Constructive.Cx.dbmL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmL

/-- info: 'TDLean.Constructive.Cx.dbmL_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmL_len

/-- info: 'TDLean.Constructive.Cx.dbmL_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmL_lead

/-- info: 'TDLean.Constructive.Cx.dbm_esum_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_esum_dsum

/-- info: 'TDLean.Constructive.Cx.dbmL_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmL_eval

/-- info: 'TDLean.Constructive.Cx.dbm_real_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_real_of

/-- info: 'TDLean.Constructive.Cx.dbm_conj_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_conj_ofR

/-- info: 'TDLean.Constructive.Cx.dbm_conj_pm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_conj_pm1

/-- info: 'TDLean.Constructive.Cx.dbm_conj_rp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_conj_rp

/-- info: 'TDLean.Constructive.Cx.dbm_mem_tlist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_mem_tlist

/-- info: 'TDLean.Constructive.Cx.dbm_mem_pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbm_mem_pscale

/-- info: 'TDLean.Constructive.Cx.dbmL_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmL_real

/-- info: 'TDLean.Constructive.Cx.dbt_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbt_term

/-- info: 'TDLean.Constructive.Cx.dbt_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbt_tail

/-- info: 'TDLean.Constructive.Cx.dbt_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbt_aux

/-- info: 'TDLean.Constructive.Cx.dbt_H0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbt_H0
