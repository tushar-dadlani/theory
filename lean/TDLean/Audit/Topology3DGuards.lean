/-
  TDLean.Audit.Topology3DGuards -- axiom guards for the combinatorial 3-manifold kernel
  (`TDLean/Topology3D/`, milestone M2 of docs/poincare_scoping.md): every theorem and the main
  definitions depend on at most `[propext, Quot.sound]` (no `Classical.choice`).

  Whitespace-lax so the guards do not depend on line wrapping.
-/
import TDLean.Topology3D.Statement
import TDLean.Topology3D.SCComplete

/-! ### `Complex` -/

/-- info: 'TDLean.Topology3D.memN_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.memN_iff

/-- info: 'TDLean.Topology3D.subN_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subN_iff

/-- info: 'TDLean.Topology3D.eqL_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.eqL_iff

/-- info: 'TDLean.Topology3D.memL_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.memL_iff

/-- info: 'TDLean.Topology3D.mem_dedupL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_dedupL

/-- info: 'TDLean.Topology3D.mem_dedupN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_dedupN

/-- info: 'TDLean.Topology3D.length_of_mem_subs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.length_of_mem_subs

/-- info: 'TDLean.Topology3D.sub_of_mem_subs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.sub_of_mem_subs

/-- info: 'TDLean.Topology3D.mem_rangeL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_rangeL

/-- info: 'TDLean.Topology3D.mem_insN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_insN

/-- info: 'TDLean.Topology3D.mem_sortN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_sortN

/-- info: 'TDLean.Topology3D.mem_insL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_insL

/-- info: 'TDLean.Topology3D.mem_sortL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_sortL

/-- info: 'TDLean.Topology3D.mem_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_faces

/-- info: 'TDLean.Topology3D.mem_verts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_verts

/-- info: 'TDLean.Topology3D.mem_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_star

/-- info: 'TDLean.Topology3D.mem_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.mem_link

/-- info: 'TDLean.Topology3D.wellFormed_facet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.wellFormed_facet

/-! ### `Closed` -/

/-- info: 'TDLean.Topology3D.findCross_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.findCross_spec

/-- info: 'TDLean.Topology3D.growTree_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.growTree_reach

/-- info: 'TDLean.Topology3D.growTree_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.growTree_sub

/-- info: 'TDLean.Topology3D.connectedOn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.connectedOn

/-- info: 'TDLean.Topology3D.connectedOn_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.connectedOn_sound

/-- info: 'TDLean.Topology3D.closedSurface' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closedSurface

/-- info: 'TDLean.Topology3D.sphere2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.sphere2

/-- info: 'TDLean.Topology3D.sphere2_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.sphere2_euler

/-- info: 'TDLean.Topology3D.connectedOn_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.connectedOn_pair

/-- info: 'TDLean.Topology3D.closedSurface_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closedSurface_sound

/-- info: 'TDLean.Topology3D.closed3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closed3

/-- info: 'TDLean.Topology3D.Closed3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Closed3

/-- info: 'TDLean.Topology3D.rangeL_succ_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.rangeL_succ_cons

/-- info: 'TDLean.Topology3D.closed3_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closed3_sound

/-! ### `EdgePath` -/

/-- info: 'TDLean.Topology3D.invW_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.invW_append

/-- info: 'TDLean.Topology3D.invW_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.invW_cons

/-- info: 'TDLean.Topology3D.invW_invW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.invW_invW

/-- info: 'TDLean.Topology3D.Step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Step

/-- info: 'TDLean.Topology3D.Equiv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv

/-- info: 'TDLean.Topology3D.Equiv.red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.red

/-- info: 'TDLean.Topology3D.Equiv.rel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.rel

/-- info: 'TDLean.Topology3D.Equiv.congr_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.congr_mul

/-- info: 'TDLean.Topology3D.Equiv.mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.mul

/-- info: 'TDLean.Topology3D.Equiv.mul_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.mul_inv

/-- info: 'TDLean.Topology3D.Equiv.conj_rel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.conj_rel

/-- info: 'TDLean.Topology3D.Equiv.conj_relInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Equiv.conj_relInv

/-- info: 'TDLean.Topology3D.freeRed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRed

/-- info: 'TDLean.Topology3D.freeRedAux_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRedAux_equiv

/-- info: 'TDLean.Topology3D.freeRed_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRed_equiv

/-- info: 'TDLean.Topology3D.equiv_of_freeRed_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.equiv_of_freeRed_eq

/-- info: 'TDLean.Topology3D.Cx.tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Cx.tree

/-- info: 'TDLean.Topology3D.Cx.pres' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.Cx.pres

/-! ### `SC` -/

/-- info: 'TDLean.Topology3D.nthL_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.nthL_mem

/-- info: 'TDLean.Topology3D.getDL_of_length_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.getDL_of_length_le

/-- info: 'TDLean.Topology3D.conjWord_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.conjWord_equiv

/-- info: 'TDLean.Topology3D.prodCert_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.prodCert_equiv

/-- info: 'TDLean.Topology3D.checkGen_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkGen_sound

/-- info: 'TDLean.Topology3D.checkFrom_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkFrom_sound

/-- info: 'TDLean.Topology3D.checkSCPres' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkSCPres

/-- info: 'TDLean.Topology3D.SCsem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SCsem

/-- info: 'TDLean.Topology3D.checkSCPres_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkSCPres_sound

/-- info: 'TDLean.Topology3D.checkSC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkSC

/-- info: 'TDLean.Topology3D.SC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SC

/-- info: 'TDLean.Topology3D.checkSC_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkSC_sound

/-- info: 'TDLean.Topology3D.SC.sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SC.sem

/-- info: 'TDLean.Topology3D.greedyWitness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.greedyWitness

/-- info: 'TDLean.Topology3D.act_of_length_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.act_of_length_le

/-- info: 'TDLean.Topology3D.PermRep.eval_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.eval_append

/-- info: 'TDLean.Topology3D.PermRep.check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.check

/-- info: 'TDLean.Topology3D.PermRep.getDL_mem_or' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.getDL_mem_or

/-- info: 'TDLean.Topology3D.PermRep.act_sig_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.act_sig_out

/-- info: 'TDLean.Topology3D.PermRep.inv_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.inv_all

/-- info: 'TDLean.Topology3D.PermRep.letter_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.letter_inv

/-- info: 'TDLean.Topology3D.PermRep.letter_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.letter_out

/-- info: 'TDLean.Topology3D.PermRep.eval_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.eval_out

/-- info: 'TDLean.Topology3D.PermRep.eval_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.eval_equiv

/-- info: 'TDLean.Topology3D.PermRep.not_SCsem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PermRep.not_SCsem

/-- info: 'TDLean.Topology3D.permRep_not_SC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.permRep_not_SC

/-! ### `SCComplete` -/

/-- info: 'TDLean.Topology3D.beqSelf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.beqSelf

/-- info: 'TDLean.Topology3D.freeRedAux_eq_foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRedAux_eq_foldl

/-- info: 'TDLean.Topology3D.freeRed_eq_foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRed_eq_foldl

/-- info: 'TDLean.Topology3D.RedS.tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.RedS.tail

/-- info: 'TDLean.Topology3D.pushL_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.pushL_true

/-- info: 'TDLean.Topology3D.pushL_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.pushL_false

/-- info: 'TDLean.Topology3D.RedS_pushL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.RedS_pushL

/-- info: 'TDLean.Topology3D.RedS_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.RedS_foldl

/-- info: 'TDLean.Topology3D.neg_neg_beq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.neg_neg_beq

/-- info: 'TDLean.Topology3D.pushL_pushL_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.pushL_pushL_neg

/-- info: 'TDLean.Topology3D.freeRed_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRed_red

/-- info: 'TDLean.Topology3D.freeRed_of_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.freeRed_of_free

/-- info: 'TDLean.Topology3D.free_iff_freeRed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.free_iff_freeRed

/-- info: 'TDLean.Topology3D.prodCert_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.prodCert_append

/-- info: 'TDLean.Topology3D.prodCert_invCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.prodCert_invCert

/-- info: 'TDLean.Topology3D.exists_nthL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.exists_nthL

/-- info: 'TDLean.Topology3D.free_invW_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.free_invW_mul

/-- info: 'TDLean.Topology3D.equiv_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.equiv_cert

/-- info: 'TDLean.Topology3D.checkGen_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkGen_complete

/-- info: 'TDLean.Topology3D.exists_checkFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.exists_checkFrom

/-- info: 'TDLean.Topology3D.checkSCPres_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkSCPres_complete

/-- info: 'TDLean.Topology3D.SC_iff_SCsem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SC_iff_SCsem

/-! ### `Homology` -/

/-- info: 'TDLean.Topology3D.length_xorV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.length_xorV

/-- info: 'TDLean.Topology3D.length_toggle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.length_toggle

/-- info: 'TDLean.Topology3D.length_zeros' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.length_zeros

/-- info: 'TDLean.Topology3D.dot_xorV' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dot_xorV

/-- info: 'TDLean.Topology3D.dot_zeros' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dot_zeros

/-- info: 'TDLean.Topology3D.dot_of_nz_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dot_of_nz_false

/-- info: 'TDLean.Topology3D.dot_toggle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dot_toggle

/-- info: 'TDLean.Topology3D.par_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.par_append

/-- info: 'TDLean.Topology3D.letterPar_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.letterPar_neg

/-- info: 'TDLean.Topology3D.par_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.par_equiv

/-- info: 'TDLean.Topology3D.H1Z2Nonzero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.H1Z2Nonzero

/-- info: 'TDLean.Topology3D.exists_getDL_of_nz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.exists_getDL_of_nz

/-- info: 'TDLean.Topology3D.SCsem_not_H1Z2Nonzero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SCsem_not_H1Z2Nonzero

/-- info: 'TDLean.Topology3D.pickPivot_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.pickPivot_spec

/-- info: 'TDLean.Topology3D.pickPivot_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.pickPivot_none

/-- info: 'TDLean.Topology3D.hasNZ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.hasNZ

/-- info: 'TDLean.Topology3D.hasNZ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.hasNZ_iff

/-- info: 'TDLean.Topology3D.length_vecOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.length_vecOf

/-- info: 'TDLean.Topology3D.dot_vecOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dot_vecOf

/-- info: 'TDLean.Topology3D.h1z2Zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.h1z2Zero

/-- info: 'TDLean.Topology3D.h1z2Zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.h1z2Zero_iff

/-- info: 'TDLean.Topology3D.h1z2Zero_of_SCsem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.h1z2Zero_of_SCsem

/-- info: 'TDLean.Topology3D.SC_h1z2Zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.SC_h1z2Zero

/-- info: 'TDLean.Topology3D.not_SC_of_h1z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.not_SC_of_h1z2

/-- info: 'TDLean.Topology3D.betti1Z2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.betti1Z2

/-- info: 'TDLean.Topology3D.z2Cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.z2Cert

/-! ### `Pachner` -/

/-- info: 'TDLean.Topology3D.eqLL_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.eqLL_iff

/-- info: 'TDLean.Topology3D.applyMove' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.applyMove

/-- info: 'TDLean.Topology3D.PLEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PLEquiv

/-- info: 'TDLean.Topology3D.PLEquiv.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PLEquiv.trans

/-- info: 'TDLean.Topology3D.PLEquiv.single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PLEquiv.single

/-- info: 'TDLean.Topology3D.runMoves_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.runMoves_sound

/-- info: 'TDLean.Topology3D.eqCx_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.eqCx_iff

/-- info: 'TDLean.Topology3D.checkPL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkPL

/-- info: 'TDLean.Topology3D.checkPL_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.checkPL_sound

/-! ### `Statement` -/

/-- info: 'TDLean.Topology3D.bdry4simplex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex

/-- info: 'TDLean.Topology3D.PoincareComb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PoincareComb

/-- info: 'TDLean.Topology3D.PoincareCombUpTo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PoincareCombUpTo

/-- info: 'TDLean.Topology3D.PoincareCombSem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PoincareCombSem

/-- info: 'TDLean.Topology3D.poincareComb_iff_upTo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.poincareComb_iff_upTo

/-- info: 'TDLean.Topology3D.PoincareCombUpTo.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PoincareCombUpTo.mono

/-- info: 'TDLean.Topology3D.PoincareCombSem.toComb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.PoincareCombSem.toComb

/-- info: 'TDLean.Topology3D.upTo_of_dichotomy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.upTo_of_dichotomy

/-- info: 'TDLean.Topology3D.dichotomy_of_checkPL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dichotomy_of_checkPL

/-- info: 'TDLean.Topology3D.dichotomy_of_h1z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dichotomy_of_h1z2

/-- info: 'TDLean.Topology3D.dichotomy_of_permRep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.dichotomy_of_permRep

/-- info: 'TDLean.Topology3D.bdry4simplex_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_closed

/-- info: 'TDLean.Topology3D.bdry4simplex_checkSC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_checkSC

/-- info: 'TDLean.Topology3D.bdry4simplex_SC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_SC

/-- info: 'TDLean.Topology3D.bdry4simplex_h1z2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_h1z2

/-- info: 'TDLean.Topology3D.bdry4simplex_betti1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_betti1

/-- info: 'TDLean.Topology3D.bdry4simplex_PL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_PL

/-- info: 'TDLean.Topology3D.subdiv13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13

/-- info: 'TDLean.Topology3D.subdiv13_from_bdry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_from_bdry

/-- info: 'TDLean.Topology3D.subdiv13_checkPL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_checkPL

/-- info: 'TDLean.Topology3D.subdiv13_PL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_PL

/-- info: 'TDLean.Topology3D.subdiv13_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_closed

/-- info: 'TDLean.Topology3D.subdiv13_checkSC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_checkSC

/-- info: 'TDLean.Topology3D.subdiv13_SC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_SC

/-- info: 'TDLean.Topology3D.subdiv13_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_instance

/-- info: 'TDLean.Topology3D.s2xs1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1

/-- info: 'TDLean.Topology3D.s2xs1_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_closed

/-- info: 'TDLean.Topology3D.s2xs1_h1z2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_h1z2

/-- info: 'TDLean.Topology3D.s2xs1_betti1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_betti1

/-- info: 'TDLean.Topology3D.s2xs1_not_SC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_not_SC

/-- info: 'TDLean.Topology3D.s2xs1_z2Cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_z2Cert

/-- info: 'TDLean.Topology3D.s2xs1_not_SC'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.s2xs1_not_SC'
