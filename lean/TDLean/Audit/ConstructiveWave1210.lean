/-
  TDLean.Audit.ConstructiveWave1210 -- axiom guards for: the pair identity behind de Bruijn s lemma, for real polynomials (dbn_pair_id, dbn_pp_gap, dbn_nz); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNPair

/-! ### W1210

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbI

/-- info: 'TDLean.Constructive.Cx.dbPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbPair

/-- info: 'TDLean.Constructive.Cx.dbn_pair_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pair_id

/-- info: 'TDLean.Constructive.Cx.dbn_K_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_K_ge

/-- info: 'TDLean.Constructive.Cx.dbn_pair_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pair_gap

/-- info: 'TDLean.Constructive.Cx.dbPP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbPP

/-- info: 'TDLean.Constructive.Cx.dbn_le_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_le_add_left

/-- info: 'TDLean.Constructive.Cx.dbn_one_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_one_nsq

/-- info: 'TDLean.Constructive.Cx.dbn_pp_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pp_aux

/-- info: 'TDLean.Constructive.Cx.dbn_pp_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pp_gap

/-- info: 'TDLean.Constructive.Cx.dbn_conj_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_conj_resp

/-- info: 'TDLean.Constructive.Cx.dbn_cc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cc

/-- info: 'TDLean.Constructive.Cx.dbn_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cj

/-- info: 'TDLean.Constructive.Cx.prodLin_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_conj

/-- info: 'TDLean.Constructive.Cx.dbPP_prodLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbPP_prodLin

/-- info: 'TDLean.Constructive.Cx.dbn_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_sq

/-- info: 'TDLean.Constructive.Cx.dbn_inv_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_inv_nn

/-- info: 'TDLean.Constructive.Cx.dbn_nsq_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_nsq_neg

/-- info: 'TDLean.Constructive.Cx.dbn_absurd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_absurd

/-- info: 'TDLean.Constructive.Cx.dbn_zero_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_zero_nsq

/-- info: 'TDLean.Constructive.Cx.dbn_nz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_nz

/-- info: 'TDLean.Constructive.Cx.dbn_ims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_ims

/-- info: 'TDLean.Constructive.Cx.dbn_ofQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_ofQ_mul

/-- info: 'TDLean.Constructive.Cx.dbn_prod_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_prod_ge

/-- info: 'TDLean.Constructive.Cx.dbK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbK

/-- info: 'TDLean.Constructive.Cx.dbn_pw_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pw_ge

/-- info: 'TDLean.Constructive.Cx.dbn_le8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_le8

/-- info: 'TDLean.Constructive.Cx.dbn_nzQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_nzQ
