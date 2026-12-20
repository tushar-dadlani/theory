/-
  TDLean.Audit.ConstructiveWave965 -- axiom guards for: a second-order slope checker, proved sound (PsCert, ps_cert_sound); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiSlope

/-! ### W965

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ps_lin_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_lin_t

/-- info: 'TDLean.Constructive.Cx.ps_linU_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_linU_t

/-- info: 'TDLean.Constructive.Cx.ps_mulT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_mulT

/-- info: 'TDLean.Constructive.Cx.ps_mulTH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_mulTH

/-- info: 'TDLean.Constructive.Cx.PsQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsQ

/-- info: 'TDLean.Constructive.Cx.PsAE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsAE

/-- info: 'TDLean.Constructive.Cx.psZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psZ

/-- info: 'TDLean.Constructive.Cx.ps_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_zero

/-- info: 'TDLean.Constructive.Cx.ps_tmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_tmul

/-- info: 'TDLean.Constructive.Cx.ps_tdn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_tdn

/-- info: 'TDLean.Constructive.Cx.ps_tup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_tup

/-- info: 'TDLean.Constructive.Cx.psAdd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psAdd

/-- info: 'TDLean.Constructive.Cx.ps_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_add

/-- info: 'TDLean.Constructive.Cx.psCmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psCmul

/-- info: 'TDLean.Constructive.Cx.ps_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cmul

/-- info: 'TDLean.Constructive.Cx.psCmulI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psCmulI

/-- info: 'TDLean.Constructive.Cx.ps_cmulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cmulI

/-- info: 'TDLean.Constructive.Cx.psNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psNeg

/-- info: 'TDLean.Constructive.Cx.ps_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_neg

/-- info: 'TDLean.Constructive.Cx.psConst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psConst

/-- info: 'TDLean.Constructive.Cx.ps_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_const

/-- info: 'TDLean.Constructive.Cx.psWh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWh

/-- info: 'TDLean.Constructive.Cx.ps_wh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wh

/-- info: 'TDLean.Constructive.Cx.psMul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psMul

/-- info: 'TDLean.Constructive.Cx.ps_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_mul

/-- info: 'TDLean.Constructive.Cx.ps_wone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wone

/-- info: 'TDLean.Constructive.Cx.ps_wenc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wenc

/-- info: 'TDLean.Constructive.Cx.ps_wid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wid

/-- info: 'TDLean.Constructive.Cx.psWqL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWqL

/-- info: 'TDLean.Constructive.Cx.psWqH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWqH

/-- info: 'TDLean.Constructive.Cx.psWq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWq

/-- info: 'TDLean.Constructive.Cx.psWok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWok

/-- info: 'TDLean.Constructive.Cx.ps_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_w

/-- info: 'TDLean.Constructive.Cx.pz_sqL_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_sqL_nn

/-- info: 'TDLean.Constructive.Cx.pz_sqH_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_sqH_nn

/-- info: 'TDLean.Constructive.Cx.ps_py2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_py2

/-- info: 'TDLean.Constructive.Cx.ps_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_pos

/-- info: 'TDLean.Constructive.Cx.ps_qinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_qinv

/-- info: 'TDLean.Constructive.Cx.ps_recip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_recip

/-- info: 'TDLean.Constructive.Cx.pz_wok_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_wok_of

/-- info: 'TDLean.Constructive.Cx.ps_wok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wok

/-- info: 'TDLean.Constructive.Cx.psXs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psXs

/-- info: 'TDLean.Constructive.Cx.psXsOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psXsOK

/-- info: 'TDLean.Constructive.Cx.ps_xs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_xs

/-- info: 'TDLean.Constructive.Cx.psYs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psYs

/-- info: 'TDLean.Constructive.Cx.ps_ys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_ys

/-- info: 'TDLean.Constructive.Cx.psWs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psWs

/-- info: 'TDLean.Constructive.Cx.ps_wsn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wsn

/-- info: 'TDLean.Constructive.Cx.ps_cos_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cos_tay

/-- info: 'TDLean.Constructive.Cx.ps_sin_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_sin_tay

/-- info: 'TDLean.Constructive.Cx.ps_tay_slope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_tay_slope

/-- info: 'TDLean.Constructive.Cx.psRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psRho

/-- info: 'TDLean.Constructive.Cx.psCq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psCq

/-- info: 'TDLean.Constructive.Cx.psSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psSq

/-- info: 'TDLean.Constructive.Cx.ps_trig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_trig

/-- info: 'TDLean.Constructive.Cx.psVq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psVq

/-- info: 'TDLean.Constructive.Cx.ps_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_V

/-- info: 'TDLean.Constructive.Cx.ps_wbL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wbL

/-- info: 'TDLean.Constructive.Cx.ps_far_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_far_term

/-- info: 'TDLean.Constructive.Cx.psFm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psFm

/-- info: 'TDLean.Constructive.Cx.psFmOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psFmOK

/-- info: 'TDLean.Constructive.Cx.ps_far_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_far_alg

/-- info: 'TDLean.Constructive.Cx.ps_fmok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_fmok

/-- info: 'TDLean.Constructive.Cx.ps_wtok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wtok

/-- info: 'TDLean.Constructive.Cx.ps_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_far

/-- info: 'TDLean.Constructive.Cx.psSlope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psSlope

/-- info: 'TDLean.Constructive.Cx.psLBc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psLBc

/-- info: 'TDLean.Constructive.Cx.ps_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_comb

/-- info: 'TDLean.Constructive.Cx.ps_grp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_grp

/-- info: 'TDLean.Constructive.Cx.psLBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psLBI

/-- info: 'TDLean.Constructive.Cx.psChkI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psChkI

/-- info: 'TDLean.Constructive.Cx.ps_fslope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_fslope

/-- info: 'TDLean.Constructive.Cx.ps_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_int

/-- info: 'TDLean.Constructive.Cx.psChkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psChkL

/-- info: 'TDLean.Constructive.Cx.ps_chkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_chkL

/-- info: 'TDLean.Constructive.Cx.PsBlk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsBlk

/-- info: 'TDLean.Constructive.Cx.psBlkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psBlkOK

/-- info: 'TDLean.Constructive.Cx.psChunks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psChunks

/-- info: 'TDLean.Constructive.Cx.psChkB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psChkB

/-- info: 'TDLean.Constructive.Cx.ps_blkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_blkOK

/-- info: 'TDLean.Constructive.Cx.ps_chunks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_chunks

/-- info: 'TDLean.Constructive.Cx.ps_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_block

/-- info: 'TDLean.Constructive.Cx.psChkC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psChkC

/-- info: 'TDLean.Constructive.Cx.psEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psEnd

/-- info: 'TDLean.Constructive.Cx.ps_covB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_covB

/-- info: 'TDLean.Constructive.Cx.ps_chunks_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_chunks_cons

/-- info: 'TDLean.Constructive.Cx.ps_chkB_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_chkB_mk

/-- info: 'TDLean.Constructive.Cx.ps_chkC_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_chkC_cons

/-- info: 'TDLean.Constructive.Cx.ps_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_all

/-- info: 'TDLean.Constructive.Cx.PsCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsCert

/-- info: 'TDLean.Constructive.Cx.psCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psCertChk

/-- info: 'TDLean.Constructive.Cx.ps_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cert_sound

/-- info: 'TDLean.Constructive.Cx.ps_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cert_eps

/-- info: 'TDLean.Constructive.Cx.ps_certChk_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_certChk_mk
