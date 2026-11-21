/-
  TDLean.Audit.ConstructiveWave1120 -- axiom guards for: the identity spread along the strip by chains (qch_zero); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftQ

/-! ### W1120

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qchq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qchq

/-- info: 'TDLean.Constructive.Cx.qch_q_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_end

/-- info: 'TDLean.Constructive.Cx.qch_q_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_nonneg

/-- info: 'TDLean.Constructive.Cx.qch_q_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_le1

/-- info: 'TDLean.Constructive.Cx.qch_q_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_last

/-- info: 'TDLean.Constructive.Cx.qch_q_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_step

/-- info: 'TDLean.Constructive.Cx.qchP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qchP

/-- info: 'TDLean.Constructive.Cx.qch_cvx_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_cvx_lo

/-- info: 'TDLean.Constructive.Cx.qch_cvx_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_cvx_hi

/-- info: 'TDLean.Constructive.Cx.qch_absq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_absq_le

/-- info: 'TDLean.Constructive.Cx.qch_imb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_imb

/-- info: 'TDLean.Constructive.Cx.qchE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qchE

/-- info: 'TDLean.Constructive.Cx.qch_box_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_box_in

/-- info: 'TDLean.Constructive.Cx.qch_dlin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_dlin

/-- info: 'TDLean.Constructive.Cx.qch_dlin0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_dlin0

/-- info: 'TDLean.Constructive.Cx.qch_abs_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_abs_mul

/-- info: 'TDLean.Constructive.Cx.qch_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_step

/-- info: 'TDLean.Constructive.Cx.qch_reflect_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_reflect_lo

/-- info: 'TDLean.Constructive.Cx.qch_reflect_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_reflect_hi

/-- info: 'TDLean.Constructive.Cx.qch_q_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_q_shift

/-- info: 'TDLean.Constructive.Cx.qch_E_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_E_le

/-- info: 'TDLean.Constructive.Cx.qch_half_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_half_ok

/-- info: 'TDLean.Constructive.Cx.qch_lo_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_lo_nonneg

/-- info: 'TDLean.Constructive.Cx.qch_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qch_zero
