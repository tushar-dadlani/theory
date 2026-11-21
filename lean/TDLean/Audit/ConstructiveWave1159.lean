/-
  TDLean.Audit.ConstructiveWave1159 -- axiom guards for: visibility: the hat weight vanishes on the line only at nonzero multiples of 2π, and is bounded below at every off-line zero position (wfv_zero2pi, wfv_line_low, wfv_adW); Move 17

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWFlowVis

/-! ### W1159

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wfv_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_two

/-- info: 'TDLean.Constructive.Cx.wfv_s2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_s2

/-- info: 'TDLean.Constructive.Cx.wfv_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_closed

/-- info: 'TDLean.Constructive.Cx.wfv_eit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_eit

/-- info: 'TDLean.Constructive.Cx.wfv_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_emit

/-- info: 'TDLean.Constructive.Cx.wfv_line_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_line_two

/-- info: 'TDLean.Constructive.Cx.wfv_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_line

/-- info: 'TDLean.Constructive.Cx.wfv_cos2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_cos2pi

/-- info: 'TDLean.Constructive.Cx.wfv_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_cancel

/-- info: 'TDLean.Constructive.Cx.wfv_ofR4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_ofR4

/-- info: 'TDLean.Constructive.Cx.wfv_zero2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_zero2pi

/-- info: 'TDLean.Constructive.Cx.wfv_q_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_q_le

/-- info: 'TDLean.Constructive.Cx.wfv_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_div

/-- info: 'TDLean.Constructive.Cx.wfvL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfvL

/-- info: 'TDLean.Constructive.Cx.wfv_bd4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_bd4

/-- info: 'TDLean.Constructive.Cx.wfv_line_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_line_low

/-- info: 'TDLean.Constructive.Cx.wfvK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfvK

/-- info: 'TDLean.Constructive.Cx.wfv_s4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_s4

/-- info: 'TDLean.Constructive.Cx.wfv_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_low

/-- info: 'TDLean.Constructive.Cx.wfv_re_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_re_neg

/-- info: 'TDLean.Constructive.Cx.wfv_re_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_re_im

/-- info: 'TDLean.Constructive.Cx.wfv_offline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_offline

/-- info: 'TDLean.Constructive.Cx.wfv_offline_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_offline_im

/-- info: 'TDLean.Constructive.Cx.wfv_adW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfv_adW
