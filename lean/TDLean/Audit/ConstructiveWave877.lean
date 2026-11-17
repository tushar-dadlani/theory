/-
  TDLean.Audit.ConstructiveWave877 -- axiom guards for: the weighted contour of ξ as a sum over model-root readings, for every weight (box_xi); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHBox

/-! ### W877

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.epsW_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsW_le

/-- info: 'TDLean.Constructive.Cx.qW_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qW_le

/-- info: 'TDLean.Constructive.Cx.AW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.AW

/-- info: 'TDLean.Constructive.Cx.AW_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.AW_ge

/-- info: 'TDLean.Constructive.Cx.m0W' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m0W

/-- info: 'TDLean.Constructive.Cx.m0W_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m0W_q

/-- info: 'TDLean.Constructive.Cx.ball_rin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_rin

/-- info: 'TDLean.Constructive.Cx.ball_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_near

/-- info: 'TDLean.Constructive.Cx.rho0_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho0_q

/-- info: 'TDLean.Constructive.Cx.ball_sub0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_sub0

/-- info: 'TDLean.Constructive.Cx.kap_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap_le

/-- info: 'TDLean.Constructive.Cx.xi_deriv_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_deriv_pt

/-- info: 'TDLean.Constructive.Cx.inM_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inM_in

/-- info: 'TDLean.Constructive.Cx.inv_le8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_le8

/-- info: 'TDLean.Constructive.Cx.inv2_le8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv2_le8

/-- info: 'TDLean.Constructive.Cx.nWr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nWr

/-- info: 'TDLean.Constructive.Cx.nWr_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nWr_q

/-- info: 'TDLean.Constructive.Cx.nWr_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nWr_read

/-- info: 'TDLean.Constructive.Cx.hp0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp0_alg

/-- info: 'TDLean.Constructive.Cx.subz_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subz_of

/-- info: 'TDLean.Constructive.Cx.box_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_xi
