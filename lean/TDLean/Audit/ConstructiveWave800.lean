/-
  TDLean.Audit.ConstructiveWave800 -- axiom guards for: the monotonicity form at rational points, and RH as a Pi01 sentence over rational tuples (reformulations; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoQ

/-! ### W800

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpt

/-- info: 'TDLean.Constructive.Cx.XiMonoQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiMonoQ

/-- info: 'TDLean.Constructive.Cx.monoQ_of_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoQ_of_mono

/-- info: 'TDLean.Constructive.Cx.mqn_inv_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqn_inv_le

/-- info: 'TDLean.Constructive.Cx.ωN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωN

/-- info: 'TDLean.Constructive.Cx.nsq_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_uc

/-- info: 'TDLean.Constructive.Cx.up_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.up_close

/-- info: 'TDLean.Constructive.Cx.up_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.up_ge

/-- info: 'TDLean.Constructive.Cx.mqK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqK

/-- info: 'TDLean.Constructive.Cx.mqw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqw

/-- info: 'TDLean.Constructive.Cx.mqw_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqw_close

/-- info: 'TDLean.Constructive.Cx.mqw_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqw_re_ge

/-- info: 'TDLean.Constructive.Cx.mball_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mball_add

/-- info: 'TDLean.Constructive.Cx.mball_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mball_neg

/-- info: 'TDLean.Constructive.Cx.mball_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mball_mono

/-- info: 'TDLean.Constructive.Cx.mball_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mball_self

/-- info: 'TDLean.Constructive.Cx.eqv_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_back

/-- info: 'TDLean.Constructive.Cx.eqv_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_shift

/-- info: 'TDLean.Constructive.Cx.mball_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mball_near

/-- info: 'TDLean.Constructive.Cx.le_of_abs_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_abs_l

/-- info: 'TDLean.Constructive.Cx.le_of_abs_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_abs_r

/-- info: 'TDLean.Constructive.Cx.mono_of_monoQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_of_monoQ

/-- info: 'TDLean.Constructive.Cx.rh_iff_monoQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_monoQ

/-- info: 'TDLean.Constructive.Cx.monoTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoTest

/-- info: 'TDLean.Constructive.Cx.monoTest_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoTest_of

/-- info: 'TDLean.Constructive.Cx.monoTest_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoTest_true

/-- info: 'TDLean.Constructive.Cx.rh_iff_monoTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_monoTest
