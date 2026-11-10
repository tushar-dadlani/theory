/-
  TDLean.Audit.ConstructiveWave757 -- axiom guards for: the 2D zeta tile evaluator (boxes for (s-1)zeta(s) and zeta(s) on a rectangle of s, any height, up to the pole) (W757).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaTile

/-! ### W757

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tl_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_shift

/-- info: 'TDLean.Constructive.Cx.tl_one_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_one_one

/-- info: 'TDLean.Constructive.Cx.tl_pow_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_pow_step

/-- info: 'TDLean.Constructive.Cx.tl_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_scale

/-- info: 'TDLean.Constructive.Cx.tl_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_diff

/-- info: 'TDLean.Constructive.Cx.tl_add_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_add_sub

/-- info: 'TDLean.Constructive.Cx.tl_rdist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_rdist

/-- info: 'TDLean.Constructive.Cx.tl_add4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_add4

/-- info: 'TDLean.Constructive.Cx.tl_smul_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_smul_step

/-- info: 'TDLean.Constructive.Cx.tl_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_h0

/-- info: 'TDLean.Constructive.Cx.tl_h_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_h_step

/-- info: 'TDLean.Constructive.Cx.tl_ml0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_ml0

/-- info: 'TDLean.Constructive.Cx.tl_ml_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_ml_step

/-- info: 'TDLean.Constructive.Cx.tl_G1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_G1

/-- info: 'TDLean.Constructive.Cx.tl_G2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_G2

/-- info: 'TDLean.Constructive.Cx.tl_G3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_G3

/-- info: 'TDLean.Constructive.Cx.tl_G4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_G4

/-- info: 'TDLean.Constructive.Cx.tl_zc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_zc

/-- info: 'TDLean.Constructive.Cx.tl_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_split

/-- info: 'TDLean.Constructive.Cx.tl_qerr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_qerr

/-- info: 'TDLean.Constructive.Cx.tl_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_m1

/-- info: 'TDLean.Constructive.Cx.q_rdist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_rdist

/-- info: 'TDLean.Constructive.Cx.psumN_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_add

/-- info: 'TDLean.Constructive.Cx.psumN_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_smul

/-- info: 'TDLean.Constructive.Cx.psumN_horner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_horner

/-- info: 'TDLean.Constructive.Cx.qsh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsh

/-- info: 'TDLean.Constructive.Cx.psumN_mul_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_mul_lin

/-- info: 'TDLean.Constructive.Cx.tlam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tlam

/-- info: 'TDLean.Constructive.Cx.npow_cshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_cshift

/-- info: 'TDLean.Constructive.Cx.pow_neg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_neg_mul

/-- info: 'TDLean.Constructive.Cx.scale_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scale_term

/-- info: 'TDLean.Constructive.Cx.psumN_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_scale

/-- info: 'TDLean.Constructive.Cx.texpR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.texpR

/-- info: 'TDLean.Constructive.Cx.exp_rem_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem_q

/-- info: 'TDLean.Constructive.Cx.tcf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcf

/-- info: 'TDLean.Constructive.Cx.term_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_tay

/-- info: 'TDLean.Constructive.Cx.hcf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcf

/-- info: 'TDLean.Constructive.Cx.bsNrm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bsNrm

/-- info: 'TDLean.Constructive.Cx.head_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.head_tay

/-- info: 'TDLean.Constructive.Cx.pwI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwI

/-- info: 'TDLean.Constructive.Cx.pwI_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwI_spec

/-- info: 'TDLean.Constructive.Cx.lamI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamI

/-- info: 'TDLean.Constructive.Cx.lamI_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamI_spec

/-- info: 'TDLean.Constructive.Cx.trB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trB

/-- info: 'TDLean.Constructive.Cx.trB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trB_spec

/-- info: 'TDLean.Constructive.Cx.tkB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tkB

/-- info: 'TDLean.Constructive.Cx.hcB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcB

/-- info: 'TDLean.Constructive.Cx.hcB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcB_spec

/-- info: 'TDLean.Constructive.Cx.hsB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsB

/-- info: 'TDLean.Constructive.Cx.hsNew' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsNew

/-- info: 'TDLean.Constructive.Cx.hsStep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsStep

/-- info: 'TDLean.Constructive.Cx.hsStep_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsStep_spec

/-- info: 'TDLean.Constructive.Cx.hs_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hs_spec

/-- info: 'TDLean.Constructive.Cx.hornB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hornB

/-- info: 'TDLean.Constructive.Cx.hornB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hornB_spec

/-- info: 'TDLean.Constructive.Cx.qshB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qshB

/-- info: 'TDLean.Constructive.Cx.qsh_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsh_box

/-- info: 'TDLean.Constructive.Cx.qmx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmx

/-- info: 'TDLean.Constructive.Cx.qmx_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmx_left

/-- info: 'TDLean.Constructive.Cx.qmx_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmx_right

/-- info: 'TDLean.Constructive.Cx.ofQ_negc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_negc

/-- info: 'TDLean.Constructive.Cx.ivAbsLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivAbsLo

/-- info: 'TDLean.Constructive.Cx.ivAbsLo_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivAbsLo_nonneg

/-- info: 'TDLean.Constructive.Cx.ivAbsLo_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivAbsLo_spec

/-- info: 'TDLean.Constructive.Cx.ivAbsHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivAbsHi

/-- info: 'TDLean.Constructive.Cx.ivAbsHi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivAbsHi_spec

/-- info: 'TDLean.Constructive.Cx.ivSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivSq

/-- info: 'TDLean.Constructive.Cx.ivSq_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivSq_spec

/-- info: 'TDLean.Constructive.Cx.ivMulP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivMulP

/-- info: 'TDLean.Constructive.Cx.ivMulP_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivMulP_spec

/-- info: 'TDLean.Constructive.Cx.inv_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_up

/-- info: 'TDLean.Constructive.Cx.zbNsqX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbNsqX

/-- info: 'TDLean.Constructive.Cx.zbInvIX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbInvIX

/-- info: 'TDLean.Constructive.Cx.zbInvX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbInvX

/-- info: 'TDLean.Constructive.Cx.zbInvOKX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbInvOKX

/-- info: 'TDLean.Constructive.Cx.inZB_invX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_invX

/-- info: 'TDLean.Constructive.Cx.boxLow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxLow

/-- info: 'TDLean.Constructive.Cx.boxLow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxLow_spec

/-- info: 'TDLean.Constructive.Cx.norm_mul_inv_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_inv_two

/-- info: 'TDLean.Constructive.Cx.tailQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tailQ

/-- info: 'TDLean.Constructive.Cx.tf_a1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_a1

/-- info: 'TDLean.Constructive.Cx.tf_a2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_a2

/-- info: 'TDLean.Constructive.Cx.tf_a3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_a3

/-- info: 'TDLean.Constructive.Cx.ofQ_mul4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_mul4

/-- info: 'TDLean.Constructive.Cx.tail_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_fac

/-- info: 'TDLean.Constructive.Cx.mod_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_shift

/-- info: 'TDLean.Constructive.Cx.sgBox3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgBox3

/-- info: 'TDLean.Constructive.Cx.sm1Box3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sm1Box3

/-- info: 'TDLean.Constructive.Cx.ztDel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztDel

/-- info: 'TDLean.Constructive.Cx.ztDd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztDd

/-- info: 'TDLean.Constructive.Cx.abs_sub_mx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sub_mx

/-- info: 'TDLean.Constructive.Cx.s_box3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.s_box3

/-- info: 'TDLean.Constructive.Cx.sm1_box3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sm1_box3

/-- info: 'TDLean.Constructive.Cx.del_box3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.del_box3

/-- info: 'TDLean.Constructive.Cx.norm_del3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_del3

/-- info: 'TDLean.Constructive.Cx.norm_s3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_s3

/-- info: 'TDLean.Constructive.Cx.ZT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZT

/-- info: 'TDLean.Constructive.Cx.tchk3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk3

/-- info: 'TDLean.Constructive.Cx.ZTTerms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZTTerms

/-- info: 'TDLean.Constructive.Cx.ztTerms_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztTerms_pt

/-- info: 'TDLean.Constructive.Cx.ztTerms_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztTerms_step

/-- info: 'TDLean.Constructive.Cx.hsK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsK

/-- info: 'TDLean.Constructive.Cx.ztE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztE

/-- info: 'TDLean.Constructive.Cx.ztE1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztE1

/-- info: 'TDLean.Constructive.Cx.ztHerr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztHerr

/-- info: 'TDLean.Constructive.Cx.ztPerr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztPerr

/-- info: 'TDLean.Constructive.Cx.qcf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcf

/-- info: 'TDLean.Constructive.Cx.qkB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qkB

/-- info: 'TDLean.Constructive.Cx.gcf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcf

/-- info: 'TDLean.Constructive.Cx.gcB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcB

/-- info: 'TDLean.Constructive.Cx.errB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errB

/-- info: 'TDLean.Constructive.Cx.ztPB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztPB

/-- info: 'TDLean.Constructive.Cx.ztT3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztT3

/-- info: 'TDLean.Constructive.Cx.ztTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztTail

/-- info: 'TDLean.Constructive.Cx.ztErr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztErr

/-- info: 'TDLean.Constructive.Cx.zgBox3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgBox3

/-- info: 'TDLean.Constructive.Cx.zgOK3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgOK3

/-- info: 'TDLean.Constructive.Cx.inZB_errB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_errB

/-- info: 'TDLean.Constructive.Cx.tchk_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk_c

/-- info: 'TDLean.Constructive.Cx.tchk_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk_l

/-- info: 'TDLean.Constructive.Cx.tchk_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk_mod

/-- info: 'TDLean.Constructive.Cx.ztile_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_dbound

/-- info: 'TDLean.Constructive.Cx.zetaG_box3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaG_box3

/-- info: 'TDLean.Constructive.Cx.ztile_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_G

/-- info: 'TDLean.Constructive.Cx.zdOK3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zdOK3

/-- info: 'TDLean.Constructive.Cx.zdBox3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zdBox3

/-- info: 'TDLean.Constructive.Cx.ztile_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_box

/-- info: 'TDLean.Constructive.Cx.zgLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgLow

/-- info: 'TDLean.Constructive.Cx.ztLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztLow

/-- info: 'TDLean.Constructive.Cx.ztile_G_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_G_low

/-- info: 'TDLean.Constructive.Cx.ztile_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_low

