/-
  TDLean.Audit.ConstructiveWave1062 -- axiom guards for: the bottom and right edges of the damped contour (le_bot_pt, le_right_pt); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiEdge

/-! ### W1062

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liPhi

/-- info: 'TDLean.Constructive.Cx.liOdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liOdd

/-- info: 'TDLean.Constructive.Cx.le_odd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_odd_alg

/-- info: 'TDLean.Constructive.Cx.le_odd_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_odd_eqv

/-- info: 'TDLean.Constructive.Cx.le_expneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_expneg

/-- info: 'TDLean.Constructive.Cx.le_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_box

/-- info: 'TDLean.Constructive.Cx.le_nsq_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_nsq_im

/-- info: 'TDLean.Constructive.Cx.le_Wb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_Wb

/-- info: 'TDLean.Constructive.Cx.le_hfz_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_hfz_norm

/-- info: 'TDLean.Constructive.Cx.le_hfz_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_hfz_im

/-- info: 'TDLean.Constructive.Cx.le_H_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_H_crude

/-- info: 'TDLean.Constructive.Cx.le_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_nn

/-- info: 'TDLean.Constructive.Cx.le_qnn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_qnn

/-- info: 'TDLean.Constructive.Cx.lfB_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lfB_nonneg

/-- info: 'TDLean.Constructive.Cx.le_addL'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_addL'

/-- info: 'TDLean.Constructive.Cx.le_addR'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_addR'

/-- info: 'TDLean.Constructive.Cx.wF_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_respects

/-- info: 'TDLean.Constructive.Cx.le_far_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_far_re

/-- info: 'TDLean.Constructive.Cx.le_F_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_F_bot

/-- info: 'TDLean.Constructive.Cx.le_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_sq

/-- info: 'TDLean.Constructive.Cx.le_phi_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_phi_bot

/-- info: 'TDLean.Constructive.Cx.le_phi_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_phi_right

/-- info: 'TDLean.Constructive.Cx.le_prod3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_prod3

/-- info: 'TDLean.Constructive.Cx.le_bot_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_bot_pt

/-- info: 'TDLean.Constructive.Cx.le_v1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_v1

/-- info: 'TDLean.Constructive.Cx.le_v2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_v2

/-- info: 'TDLean.Constructive.Cx.le_vsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_vsum

/-- info: 'TDLean.Constructive.Cx.le_far1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_far1

/-- info: 'TDLean.Constructive.Cx.le_H_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_H_right

/-- info: 'TDLean.Constructive.Cx.le_right_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_right_pt
