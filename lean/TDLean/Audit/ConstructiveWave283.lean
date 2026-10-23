/-
  TDLean.Audit.ConstructiveWave283 -- axiom guards for: Constructive ladder -- W283-285: RH up to height 15 (sharp Lipschitz constants, injectivity of xi on the hole by Cauchy's estimate, zeros on the line and unique, the first zero located to 0.0255).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLipQ
import TDLean.Constructive.CxRH15
import TDLean.Constructive.CxXiLine

/-! ### Constructive ladder -- W283-285: RH up to height 15 (sharp Lipschitz constants, injectivity of xi on the hole by Cauchy's estimate, zeros on the line and unique, the first zero located to 0.0255)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lipq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lipq_alg

/-- info: 'TDLean.Constructive.Cx.evalP_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_lip

/-- info: 'TDLean.Constructive.Cx.qpw_cx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_cx

/-- info: 'TDLean.Constructive.Cx.tM_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tM_nonneg

/-- info: 'TDLean.Constructive.Cx.powd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.powd_alg

/-- info: 'TDLean.Constructive.Cx.pow_lipM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_lipM

/-- info: 'TDLean.Constructive.Cx.psd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psd_alg

/-- info: 'TDLean.Constructive.Cx.muld_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muld_alg

/-- info: 'TDLean.Constructive.Cx.term_lipM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_lipM

/-- info: 'TDLean.Constructive.Cx.psumN_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_lip

/-- info: 'TDLean.Constructive.Cx.tS_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tS_inv

/-- info: 'TDLean.Constructive.Cx.tS_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tS_le

/-- info: 'TDLean.Constructive.Cx.xi_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_err

/-- info: 'TDLean.Constructive.Cx.evalP_peval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.evalP_peval

/-- info: 'TDLean.Constructive.Cx.zsh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsh_alg

/-- info: 'TDLean.Constructive.Cx.db_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_le1

/-- info: 'TDLean.Constructive.Cx.db_lem1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_lem1

/-- info: 'TDLean.Constructive.Cx.ds_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds_db

/-- info: 'TDLean.Constructive.Cx.zC_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zC_ball

/-- info: 'TDLean.Constructive.Cx.polyz_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polyz_hasDeriv

/-- info: 'TDLean.Constructive.Cx.xiz_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiz_hasDeriv

/-- info: 'TDLean.Constructive.Cx.cm1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cm1_bd

/-- info: 'TDLean.Constructive.Cx.K_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_bd

/-- info: 'TDLean.Constructive.Cx.FE_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE_resp

/-- info: 'TDLean.Constructive.Cx.FE'_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE'_resp

/-- info: 'TDLean.Constructive.Cx.FE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE_bd

/-- info: 'TDLean.Constructive.Cx.FE'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE'_bd

/-- info: 'TDLean.Constructive.Cx.ds_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds_resp

/-- info: 'TDLean.Constructive.Cx.FE_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE_uc

/-- info: 'TDLean.Constructive.Cx.cm1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cm1_alg

/-- info: 'TDLean.Constructive.Cx.ush_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ush_alg

/-- info: 'TDLean.Constructive.Cx.udecC_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.udecC_alg

/-- info: 'TDLean.Constructive.Cx.KF_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KF_small

/-- info: 'TDLean.Constructive.Cx.FE_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE_small

/-- info: 'TDLean.Constructive.Cx.rH_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rH_le

/-- info: 'TDLean.Constructive.Cx.subxy_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subxy_alg

/-- info: 'TDLean.Constructive.Cx.sdiff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sdiff_alg

/-- info: 'TDLean.Constructive.Cx.lipc1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lipc1

/-- info: 'TDLean.Constructive.Cx.lipc2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lipc2

/-- info: 'TDLean.Constructive.Cx.FE_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FE_lip

/-- info: 'TDLean.Constructive.Cx.lipq2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lipq2_alg

/-- info: 'TDLean.Constructive.Cx.lowdiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowdiff

/-- info: 'TDLean.Constructive.Cx.fediff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fediff_alg

/-- info: 'TDLean.Constructive.Cx.kg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kg_alg

/-- info: 'TDLean.Constructive.Cx.normK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normK

/-- info: 'TDLean.Constructive.Cx.cInj_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cInj_ok

/-- info: 'TDLean.Constructive.Cx.hole_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole_inj

/-- info: 'TDLean.Constructive.Cx.hole_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole_eq

/-- info: 'TDLean.Constructive.Cx.norm_imag_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_imag_mul

/-- info: 'TDLean.Constructive.Cx.hd_of_im0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hd_of_im0

/-- info: 'TDLean.Constructive.Cx.hd_of_re0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hd_of_re0

/-- info: 'TDLean.Constructive.Cx.refl_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_alg

/-- info: 'TDLean.Constructive.Cx.rdiff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rdiff_alg

/-- info: 'TDLean.Constructive.Cx.xi_mirror_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_mirror_zero

/-- info: 'TDLean.Constructive.Cx.hole_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole_line

/-- info: 'TDLean.Constructive.Cx.hole_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole_unique

/-- info: 'TDLean.Constructive.Cx.xi_box'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_box'

/-- info: 'TDLean.Constructive.Cx.zero_in_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_in_hole

/-- info: 'TDLean.Constructive.Cx.line_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_hole

/-- info: 'TDLean.Constructive.Cx.line_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_loc

/-- info: 'TDLean.Constructive.Cx.rho15_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho15_zero

/-- info: 'TDLean.Constructive.Cx.rho15_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho15_hole

/-- info: 'TDLean.Constructive.Cx.rho15_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho15_loc

/-- info: 'TDLean.Constructive.Cx.rh15_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh15_upper

/-- info: 'TDLean.Constructive.Cx.rh_upto_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_15

