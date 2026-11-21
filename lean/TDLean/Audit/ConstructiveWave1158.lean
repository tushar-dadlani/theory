/-
  TDLean.Audit.ConstructiveWave1158 -- axiom guards for: the Weil flow: an arithmetic pairing on real shifts of the B-spline, translation invariance, and RH ⇔ the pairing is positive (wflowP, wflowP_transl, wflowP_unit, rh_iff_wflow_pos); Move 17

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWFlow

/-! ### W1158

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wf_cIm_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_cIm_neg

/-- info: 'TDLean.Constructive.Cx.wf_neg_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_neg_neg

/-- info: 'TDLean.Constructive.Cx.wf_paE_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_paE_resp

/-- info: 'TDLean.Constructive.Cx.qsCos_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_neg

/-- info: 'TDLean.Constructive.Cx.qSh_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSh_neg

/-- info: 'TDLean.Constructive.Cx.WV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WV

/-- info: 'TDLean.Constructive.Cx.wfRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRow

/-- info: 'TDLean.Constructive.Cx.wfQF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfQF

/-- info: 'TDLean.Constructive.Cx.wflowW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowW

/-- info: 'TDLean.Constructive.Cx.wflowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP

/-- info: 'TDLean.Constructive.Cx.wflowT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowT

/-- info: 'TDLean.Constructive.Cx.wflowScale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowScale

/-- info: 'TDLean.Constructive.Cx.wfRS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRS

/-- info: 'TDLean.Constructive.Cx.wfS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS

/-- info: 'TDLean.Constructive.Cx.wfRow_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRow_val

/-- info: 'TDLean.Constructive.Cx.wfQF_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfQF_val

/-- info: 'TDLean.Constructive.Cx.wflowP_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_val

/-- info: 'TDLean.Constructive.Cx.wf_tr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_tr_alg

/-- info: 'TDLean.Constructive.Cx.wfRS_transl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRS_transl

/-- info: 'TDLean.Constructive.Cx.wfS_transl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_transl

/-- info: 'TDLean.Constructive.Cx.wflowP_transl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_transl

/-- info: 'TDLean.Constructive.Cx.wflowP_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_unit

/-- info: 'TDLean.Constructive.Cx.wflowP_unitT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_unitT

/-- info: 'TDLean.Constructive.Cx.wfS_nil_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_nil_r

/-- info: 'TDLean.Constructive.Cx.wf_cons_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_cons_alg

/-- info: 'TDLean.Constructive.Cx.wf_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_swap

/-- info: 'TDLean.Constructive.Cx.wfS_cons_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_cons_r

/-- info: 'TDLean.Constructive.Cx.wfS_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_symm

/-- info: 'TDLean.Constructive.Cx.wflowP_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_symm

/-- info: 'TDLean.Constructive.Cx.wfS_append_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_append_l

/-- info: 'TDLean.Constructive.Cx.wflowP_append_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_append_l

/-- info: 'TDLean.Constructive.Cx.wflowP_append_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_append_r

/-- info: 'TDLean.Constructive.Cx.wfS_scale_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfS_scale_l

/-- info: 'TDLean.Constructive.Cx.wflowP_scale_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_scale_l

/-- info: 'TDLean.Constructive.Cx.wflowP_scale_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_scale_r

/-- info: 'TDLean.Constructive.Cx.wfRK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRK

/-- info: 'TDLean.Constructive.Cx.wfC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfC

/-- info: 'TDLean.Constructive.Cx.wfSn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfSn

/-- info: 'TDLean.Constructive.Cx.qAdm_lineR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qAdm_lineR

/-- info: 'TDLean.Constructive.Cx.wfRow_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRow_line

/-- info: 'TDLean.Constructive.Cx.wf_kc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_kc

/-- info: 'TDLean.Constructive.Cx.wfRK_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfRK_split

/-- info: 'TDLean.Constructive.Cx.wfQF_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfQF_line

/-- info: 'TDLean.Constructive.Cx.wflowW_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowW_line

/-- info: 'TDLean.Constructive.Cx.wflowW_linePos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowW_linePos

/-- info: 'TDLean.Constructive.Cx.rh_wflow_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_wflow_pos

/-- info: 'TDLean.Constructive.Cx.wfPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfPair

/-- info: 'TDLean.Constructive.Cx.wflowP_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflowP_pair

/-- info: 'TDLean.Constructive.Cx.wflow_pair_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wflow_pair_le

/-- info: 'TDLean.Constructive.Cx.rh_iff_wflow_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_wflow_pos
