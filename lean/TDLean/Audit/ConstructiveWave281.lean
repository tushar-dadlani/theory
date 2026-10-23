/-
  TDLean.Audit.ConstructiveWave281 -- axiom guards for: Constructive ladder --
  W281: the polynomial model of I(w) on the box (truncation for Re w <= 1/2, the second-order midpoint
  rule on every piece with its 1000-piece error certificate, the series in h, and the model theorem)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaModel

/-- info: 'TDLean.Constructive.Cx.re_thV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_thV

/-- info: 'TDLean.Constructive.Cx.thexp_termV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thexp_termV

/-- info: 'TDLean.Constructive.Cx.tail_exp_mV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_mV

/-- info: 'TDLean.Constructive.Cx.gv_tailV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gv_tailV

/-- info: 'TDLean.Constructive.Cx.gv_splitV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gv_splitV

/-- info: 'TDLean.Constructive.Cx.thexp_term2V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thexp_term2V

/-- info: 'TDLean.Constructive.Cx.tail_exp_uV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_uV

/-- info: 'TDLean.Constructive.Cx.GV_far_bdV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GV_far_bdV

/-- info: 'TDLean.Constructive.Cx.hUV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hUV

/-- info: 'TDLean.Constructive.Cx.piece_farV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_farV

/-- info: 'TDLean.Constructive.Cx.Iw_farV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_farV

/-- info: 'TDLean.Constructive.Cx.gT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gT

/-- info: 'TDLean.Constructive.Cx.thωV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thωV

/-- info: 'TDLean.Constructive.Cx.gT_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gT_uci

/-- info: 'TDLean.Constructive.Cx.Iw_truncV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_truncV

/-- info: 'TDLean.Constructive.Cx.pdel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdel

/-- info: 'TDLean.Constructive.Cx.pEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEnd

/-- info: 'TDLean.Constructive.Cx.eD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eD

/-- info: 'TDLean.Constructive.Cx.wN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wN

/-- info: 'TDLean.Constructive.Cx.pFm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pFm

/-- info: 'TDLean.Constructive.Cx.pAarg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pAarg

/-- info: 'TDLean.Constructive.Cx.pEAw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEAw

/-- info: 'TDLean.Constructive.Cx.pKw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pKw

/-- info: 'TDLean.Constructive.Cx.errOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errOK

/-- info: 'TDLean.Constructive.Cx.errOK_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errOK_parts

/-- info: 'TDLean.Constructive.Cx.pEnd_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEnd_abs

/-- info: 'TDLean.Constructive.Cx.pm_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pm_lo

/-- info: 'TDLean.Constructive.Cx.pm_hi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pm_hi

/-- info: 'TDLean.Constructive.Cx.pEnd_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEnd_nonneg

/-- info: 'TDLean.Constructive.Cx.pEnd_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEnd_lt

/-- info: 'TDLean.Constructive.Cx.pMid_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pMid_abs

/-- info: 'TDLean.Constructive.Cx.Φw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Φw

/-- info: 'TDLean.Constructive.Cx.D1w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D1w

/-- info: 'TDLean.Constructive.Cx.D2w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D2w

/-- info: 'TDLean.Constructive.Cx.re_thC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_thC

/-- info: 'TDLean.Constructive.Cx.Fm_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fm_bound

/-- info: 'TDLean.Constructive.Cx.split2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split2_alg

/-- info: 'TDLean.Constructive.Cx.gT_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gT_resp

/-- info: 'TDLean.Constructive.Cx.gT_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gT_at

/-- info: 'TDLean.Constructive.Cx.piece_remW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_remW

/-- info: 'TDLean.Constructive.Cx.pEnd_le_pMid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEnd_le_pMid

/-- info: 'TDLean.Constructive.Cx.pMid_le_pEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pMid_le_pEnd

/-- info: 'TDLean.Constructive.Cx.Tj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tj

/-- info: 'TDLean.Constructive.Cx.piece_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_w

/-- info: 'TDLean.Constructive.Cx.runE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE

/-- info: 'TDLean.Constructive.Cx.sumE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumE

/-- info: 'TDLean.Constructive.Cx.runE_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_nil

/-- info: 'TDLean.Constructive.Cx.runE_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_cons

/-- info: 'TDLean.Constructive.Cx.runE_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_append

/-- info: 'TDLean.Constructive.Cx.Tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tsum

/-- info: 'TDLean.Constructive.Cx.intI_pEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_pEnd

/-- info: 'TDLean.Constructive.Cx.sum2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum2_alg

/-- info: 'TDLean.Constructive.Cx.add0_algW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.add0_algW

/-- info: 'TDLean.Constructive.Cx.qS_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qS_add

/-- info: 'TDLean.Constructive.Cx.runE_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_int

/-- info: 'TDLean.Constructive.Cx.shift_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_algT

/-- info: 'TDLean.Constructive.Cx.term_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_algT

/-- info: 'TDLean.Constructive.Cx.qW2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qW2

/-- info: 'TDLean.Constructive.Cx.qW3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qW3

/-- info: 'TDLean.Constructive.Cx.Xp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xp

/-- info: 'TDLean.Constructive.Cx.phi_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_shift

/-- info: 'TDLean.Constructive.Cx.Tj_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tj_factor

/-- info: 'TDLean.Constructive.Cx.lsumP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsumP

/-- info: 'TDLean.Constructive.Cx.lsumP_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsumP_congr

/-- info: 'TDLean.Constructive.Cx.add4_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.add4_algT

/-- info: 'TDLean.Constructive.Cx.lsumP_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsumP_add

/-- info: 'TDLean.Constructive.Cx.SsumT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SsumT

/-- info: 'TDLean.Constructive.Cx.Tsum_eq_Ssum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tsum_eq_Ssum

/-- info: 'TDLean.Constructive.Cx.psumK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumK

/-- info: 'TDLean.Constructive.Cx.psumK_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumK_congr

/-- info: 'TDLean.Constructive.Cx.psumK_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumK_add

/-- info: 'TDLean.Constructive.Cx.psumK_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumK_zero

/-- info: 'TDLean.Constructive.Cx.psd_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psd_algT

/-- info: 'TDLean.Constructive.Cx.psumN_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_mul

/-- info: 'TDLean.Constructive.Cx.pow_step_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_step_algT

/-- info: 'TDLean.Constructive.Cx.pow_ofRT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ofRT

/-- info: 'TDLean.Constructive.Cx.cfT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cfT

/-- info: 'TDLean.Constructive.Cx.dist_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_algT

/-- info: 'TDLean.Constructive.Cx.lin_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_algT

/-- info: 'TDLean.Constructive.Cx.zero_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_algT

/-- info: 'TDLean.Constructive.Cx.Pex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pex

/-- info: 'TDLean.Constructive.Cx.lsum_psum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsum_psum

/-- info: 'TDLean.Constructive.Cx.split_algT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split_algT

/-- info: 'TDLean.Constructive.Cx.Ssum_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ssum_split

/-- info: 'TDLean.Constructive.Cx.pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_le

/-- info: 'TDLean.Constructive.Cx.normWq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normWq

/-- info: 'TDLean.Constructive.Cx.norm_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_pow_le

/-- info: 'TDLean.Constructive.Cx.decomp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decomp_alg

/-- info: 'TDLean.Constructive.Cx.normG_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normG_le

/-- info: 'TDLean.Constructive.Cx.TB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TB

/-- info: 'TDLean.Constructive.Cx.rem_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem_bound

/-- info: 'TDLean.Constructive.Cx.gb0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gb0

/-- info: 'TDLean.Constructive.Cx.gb1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gb1

/-- info: 'TDLean.Constructive.Cx.gb2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gb2

/-- info: 'TDLean.Constructive.Cx.XBp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XBp

/-- info: 'TDLean.Constructive.Cx.XBsum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XBsum

/-- info: 'TDLean.Constructive.Cx.xb_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xb_le

/-- info: 'TDLean.Constructive.Cx.tail_boundT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_boundT

/-- info: 'TDLean.Constructive.Cx.cflin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cflin_alg

/-- info: 'TDLean.Constructive.Cx.mErrK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mErrK

/-- info: 'TDLean.Constructive.Cx.qsumK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsumK

/-- info: 'TDLean.Constructive.Cx.rad0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad0

/-- info: 'TDLean.Constructive.Cx.rad1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad1

/-- info: 'TDLean.Constructive.Cx.rad2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad2

/-- info: 'TDLean.Constructive.Cx.Prat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Prat

/-- info: 'TDLean.Constructive.Cx.MomErr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MomErr

/-- info: 'TDLean.Constructive.Cx.psumK_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumK_sub

/-- info: 'TDLean.Constructive.Cx.norm_psumK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_psumK

/-- info: 'TDLean.Constructive.Cx.mom_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_err

/-- info: 'TDLean.Constructive.Cx.chain_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_alg

/-- info: 'TDLean.Constructive.Cx.spt_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spt_alg

/-- info: 'TDLean.Constructive.Cx.Etr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Etr

/-- info: 'TDLean.Constructive.Cx.I_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I_model

/-- info: 'TDLean.Constructive.Cx.datE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE

/-- info: 'TDLean.Constructive.Cx.datE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_ok

/-- info: 'TDLean.Constructive.Cx.datE_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_len

/-- info: 'TDLean.Constructive.Cx.datE_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_sum
