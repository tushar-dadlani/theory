/-
  TDLean.Audit.ConstructiveWave189 -- axiom guards for: Constructive ladder --
  Backlund's bound for zeta along [1/2, 2] + iT

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaArg

/-- info: 'TDLean.Constructive.Cx.deriv_lip_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_lip_dep

/-- info: 'TDLean.Constructive.Cx.deriv_ucF_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_ucF_dep

/-- info: 'TDLean.Constructive.Cx.D8_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_respects

/-- info: 'TDLean.Constructive.Cx.eta_pow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_pow_bd

/-- info: 'TDLean.Constructive.Cx.approx_combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.approx_combine

/-- info: 'TDLean.Constructive.Cx.poly_approx2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_approx2

/-- info: 'TDLean.Constructive.Cx.pd_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pd_pos

/-- info: 'TDLean.Constructive.Cx.zrect_D8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrect_D8

/-- info: 'TDLean.Constructive.Cx.D8_DS'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_DS'

/-- info: 'TDLean.Constructive.Cx.D8_hz4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_hz4

/-- info: 'TDLean.Constructive.Cx.zeta_uF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_uF

/-- info: 'TDLean.Constructive.Cx.zeta_uF'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_uF'

/-- info: 'TDLean.Constructive.Cx.zeta_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_der

/-- info: 'TDLean.Constructive.Cx.zetaHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaHolo

/-- info: 'TDLean.Constructive.Cx.Q_qpw_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q_qpw_inv

/-- info: 'TDLean.Constructive.Cx.qpw_invE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_invE

/-- info: 'TDLean.Constructive.Cx.Q_qpw_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q_qpw_inv_le

/-- info: 'TDLean.Constructive.Cx.qpw_invE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_invE_le

/-- info: 'TDLean.Constructive.Cx.zDeg_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zDeg_spec

/-- info: 'TDLean.Constructive.Cx.z_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z_budget

/-- info: 'TDLean.Constructive.Cx.zq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zq

/-- info: 'TDLean.Constructive.Cx.zeta_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_piece

/-- info: 'TDLean.Constructive.Cx.box_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_lo

/-- info: 'TDLean.Constructive.Cx.q_quarter_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_quarter_lo

/-- info: 'TDLean.Constructive.Cx.q_one_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_one_lo

/-- info: 'TDLean.Constructive.Cx.seg_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_box

/-- info: 'TDLean.Constructive.Cx.abs_le_of_01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_le_of_01

/-- info: 'TDLean.Constructive.Cx.zrect_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrect_bd

/-- info: 'TDLean.Constructive.Cx.hDB15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hDB15

/-- info: 'TDLean.Constructive.Cx.backlund_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.backlund_piece

/-- info: 'TDLean.Constructive.Cx.xc_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_ok

/-- info: 'TDLean.Constructive.Cx.xc_adj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_adj

/-- info: 'TDLean.Constructive.Cx.xc_ends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_ends
