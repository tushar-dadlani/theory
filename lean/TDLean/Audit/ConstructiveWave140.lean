/-
  TDLean.Audit.ConstructiveWave140 -- axiom guards for: Constructive ladder --
  the `θ` transformation at rational squares and at real points.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTheta2

/-- info: 'TDLean.Constructive.Cx.theta_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_sq

/-- info: 'TDLean.Constructive.Cx.pt_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_respects

/-- info: 'TDLean.Constructive.Cx.pt_coef_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_coef_nonneg

/-- info: 'TDLean.Constructive.Cx.pt_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_norm

/-- info: 'TDLean.Constructive.Cx.pt_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_mono

/-- info: 'TDLean.Constructive.Cx.gG_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_pt

/-- info: 'TDLean.Constructive.Cx.gC_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gC_pt

/-- info: 'TDLean.Constructive.Cx.pt_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_dbound

/-- info: 'TDLean.Constructive.Cx.gPer_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPer_pt

/-- info: 'TDLean.Constructive.Cx.gWW_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWW_pt

/-- info: 'TDLean.Constructive.Cx.theta_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_rat

/-- info: 'TDLean.Constructive.Cx.pt_coef_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_coef_le

/-- info: 'TDLean.Constructive.Cx.pt_diff_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_diff_aux

/-- info: 'TDLean.Constructive.Cx.pt_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_diff

/-- info: 'TDLean.Constructive.Cx.qsmall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsmall

/-- info: 'TDLean.Constructive.Cx.dsum_sub'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_sub'

/-- info: 'TDLean.Constructive.Cx.psi_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_close

/-- info: 'TDLean.Constructive.Cx.rat_qr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rat_qr

/-- info: 'TDLean.Constructive.Cx.rat_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rat_near

/-- info: 'TDLean.Constructive.Cx.near_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_lo

/-- info: 'TDLean.Constructive.Cx.near_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_hi

/-- info: 'TDLean.Constructive.Cx.inv_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_bounds

/-- info: 'TDLean.Constructive.Cx.sq_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_close

/-- info: 'TDLean.Constructive.Cx.inv_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_close

/-- info: 'TDLean.Constructive.Cx.theta_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_err

/-- info: 'TDLean.Constructive.Cx.qsmall'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsmall'

/-- info: 'TDLean.Constructive.Cx.thE_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thE_pos

/-- info: 'TDLean.Constructive.Cx.th_hD1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_hD1

/-- info: 'TDLean.Constructive.Cx.th_hD2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_hD2

/-- info: 'TDLean.Constructive.Cx.th_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_T

/-- info: 'TDLean.Constructive.Cx.th_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_n1

/-- info: 'TDLean.Constructive.Cx.th_n2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_n2

/-- info: 'TDLean.Constructive.Cx.th_n3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_n3

/-- info: 'TDLean.Constructive.Cx.th_sum21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_sum21

/-- info: 'TDLean.Constructive.Cx.theta_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_real
