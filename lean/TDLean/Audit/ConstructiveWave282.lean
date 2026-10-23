/-
  TDLean.Audit.ConstructiveWave282 -- axiom guards for: Constructive ladder -- W282: xi has no zero in the box 0 <= Re s <= 1, 0 <= Im s <= 15 outside a small disc around 1/2 + 14.1347i (complex-rational polynomials, the polynomial model of xi on two discs, quadtree certificates of tiles).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyQ
import TDLean.Constructive.CxXiBox
import TDLean.Constructive.CxXiCert0
import TDLean.Constructive.CxXiCert1
import TDLean.Constructive.CxXiCover
import TDLean.Constructive.CxXiPoly

/-! ### Constructive ladder -- W282: xi has no zero in the box 0 <= Re s <= 1, 0 <= Im s <= 15 outside a small disc around 1/2 + 14.1347i (complex-rational polynomials, the polynomial model of xi on two discs, quadtree certificates of tiles)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cq_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cq_respects

/-- info: 'TDLean.Constructive.Cx.cq_add_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cq_add_alg

/-- info: 'TDLean.Constructive.Cx.cq_mul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cq_mul_alg

/-- info: 'TDLean.Constructive.Cx.cq_neg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cq_neg_alg

/-- info: 'TDLean.Constructive.Cx.qcAdd_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcAdd_spec

/-- info: 'TDLean.Constructive.Cx.qcMul_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcMul_spec

/-- info: 'TDLean.Constructive.Cx.qcNeg_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcNeg_spec

/-- info: 'TDLean.Constructive.Cx.qcConj_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcConj_spec

/-- info: 'TDLean.Constructive.Cx.conj_add_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_add_mul

/-- info: 'TDLean.Constructive.Cx.evadd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evadd_alg

/-- info: 'TDLean.Constructive.Cx.addz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.addz_alg

/-- info: 'TDLean.Constructive.Cx.zadd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zadd_alg

/-- info: 'TDLean.Constructive.Cx.evalP_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_add

/-- info: 'TDLean.Constructive.Cx.evsc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evsc_alg

/-- info: 'TDLean.Constructive.Cx.mul_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_zero_alg

/-- info: 'TDLean.Constructive.Cx.evalP_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_scale

/-- info: 'TDLean.Constructive.Cx.evalP_zcons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_zcons

/-- info: 'TDLean.Constructive.Cx.evmul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evmul_alg

/-- info: 'TDLean.Constructive.Cx.zero_mul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_mul_alg

/-- info: 'TDLean.Constructive.Cx.evalP_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_mul

/-- info: 'TDLean.Constructive.Cx.negsum_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negsum_alg

/-- info: 'TDLean.Constructive.Cx.evalP_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_neg

/-- info: 'TDLean.Constructive.Cx.evneg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evneg_alg

/-- info: 'TDLean.Constructive.Cx.evalP_negArg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_negArg

/-- info: 'TDLean.Constructive.Cx.evalP_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_conj

/-- info: 'TDLean.Constructive.Cx.evsh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evsh_alg

/-- info: 'TDLean.Constructive.Cx.evalP_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_shift

/-- info: 'TDLean.Constructive.Cx.norm_cqc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cqc

/-- info: 'TDLean.Constructive.Cx.evalP_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_bound

/-- info: 'TDLean.Constructive.Cx.lower_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lower_alg

/-- info: 'TDLean.Constructive.Cx.norm_cqc_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cqc_ge

/-- info: 'TDLean.Constructive.Cx.evalP_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_lower

/-- info: 'TDLean.Constructive.Cx.zst_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zst_alg

/-- info: 'TDLean.Constructive.Cx.evalP_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_zeros

/-- info: 'TDLean.Constructive.Cx.cf3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cf3_alg

/-- info: 'TDLean.Constructive.Cx.cx3_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cx3_spec

/-- info: 'TDLean.Constructive.Cx.term_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_spec

/-- info: 'TDLean.Constructive.Cx.prat_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prat_poly

/-- info: 'TDLean.Constructive.Cx.diff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diff_alg

/-- info: 'TDLean.Constructive.Cx.tab_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tab_close

/-- info: 'TDLean.Constructive.Cx.lzerr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzerr_alg

/-- info: 'TDLean.Constructive.Cx.I_tab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I_tab

/-- info: 'TDLean.Constructive.Cx.conj_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_resp

/-- info: 'TDLean.Constructive.Cx.norm_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_conj

/-- info: 'TDLean.Constructive.Cx.evalP_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_respects

/-- info: 'TDLean.Constructive.Cx.cjw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cjw_alg

/-- info: 'TDLean.Constructive.Cx.cjneg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cjneg_alg

/-- info: 'TDLean.Constructive.Cx.cjsub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cjsub_alg

/-- info: 'TDLean.Constructive.Cx.cjcj_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cjcj_alg

/-- info: 'TDLean.Constructive.Cx.I2_tab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I2_tab

/-- info: 'TDLean.Constructive.Cx.apoly_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apoly_alg

/-- info: 'TDLean.Constructive.Cx.xierr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xierr_alg

/-- info: 'TDLean.Constructive.Cx.addz2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.addz2_alg

/-- info: 'TDLean.Constructive.Cx.xi_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_model

/-- info: 'TDLean.Constructive.Cx.lowQ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowQ_spec

/-- info: 'TDLean.Constructive.Cx.udec_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.udec_alg

/-- info: 'TDLean.Constructive.Cx.trix_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trix_alg

/-- info: 'TDLean.Constructive.Cx.tile_nz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tile_nz

/-- info: 'TDLean.Constructive.Cx.le_of_abs_le_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_abs_le_l

/-- info: 'TDLean.Constructive.Cx.le_of_abs_le_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_abs_le_r

/-- info: 'TDLean.Constructive.Cx.qhalf_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qhalf_lo

/-- info: 'TDLean.Constructive.Cx.qhalf_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qhalf_hi

/-- info: 'TDLean.Constructive.Cx.cell_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cell_split

/-- info: 'TDLean.Constructive.Cx.norm_cqsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cqsub

/-- info: 'TDLean.Constructive.Cx.cell_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cell_norm

/-- info: 'TDLean.Constructive.Cx.out_absurd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_absurd

/-- info: 'TDLean.Constructive.Cx.tri3c_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri3c_alg

/-- info: 'TDLean.Constructive.Cx.qt_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_cover

/-- info: 'TDLean.Constructive.Cx.eRm_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eRm_ok

/-- info: 'TDLean.Constructive.Cx.clampL_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampL_abs

/-- info: 'TDLean.Constructive.Cx.clampL_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampL_real

/-- info: 'TDLean.Constructive.Cx.reading_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reading_abs

/-- info: 'TDLean.Constructive.Cx.cover_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover_real

/-- info: 'TDLean.Constructive.Cx.tabC0_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC0_ok

/-- info: 'TDLean.Constructive.Cx.EbC0_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbC0_ok

/-- info: 'TDLean.Constructive.Cx.ctrC0_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ctrC0_ok

/-- info: 'TDLean.Constructive.Cx.cover0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover0

/-- info: 'TDLean.Constructive.Cx.tabC1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC1_ok

/-- info: 'TDLean.Constructive.Cx.EbC1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbC1_ok

/-- info: 'TDLean.Constructive.Cx.ctrC1_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ctrC1_ok

/-- info: 'TDLean.Constructive.Cx.cover1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover1

/-- info: 'TDLean.Constructive.Cx.vshift_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vshift_alg

/-- info: 'TDLean.Constructive.Cx.vsub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vsub_alg

/-- info: 'TDLean.Constructive.Cx.abs_sub_le_of_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sub_le_of_R

/-- info: 'TDLean.Constructive.Cx.read_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.read_lo

/-- info: 'TDLean.Constructive.Cx.read_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.read_hi

/-- info: 'TDLean.Constructive.Cx.re_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_shift

/-- info: 'TDLean.Constructive.Cx.xi_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_box

