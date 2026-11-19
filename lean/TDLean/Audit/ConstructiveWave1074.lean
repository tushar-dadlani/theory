/-
  TDLean.Audit.ConstructiveWave1074 -- axiom guards for: hyperbolicity of the Jensen polynomials implies RH, given positivity of γ (jg_mono_of, jensen_rh_of); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgRH

/-! ### W1074

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jgPL_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgPL_one

/-- info: 'TDLean.Constructive.Cx.jg_nsq8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq8

/-- info: 'TDLean.Constructive.Cx.jg_cancel64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_cancel64

/-- info: 'TDLean.Constructive.Cx.jg_Qmono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_Qmono

/-- info: 'TDLean.Constructive.Cx.jgE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgE

/-- info: 'TDLean.Constructive.Cx.jg_qE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_qE

/-- info: 'TDLean.Constructive.Cx.jg_polyaE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_polyaE

/-- info: 'TDLean.Constructive.Cx.jg_nsq_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq_diff

/-- info: 'TDLean.Constructive.Cx.jg_nsq_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq_lip

/-- info: 'TDLean.Constructive.Cx.jg_inv_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_inv_le1

/-- info: 'TDLean.Constructive.Cx.jg_eps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_eps_le

/-- info: 'TDLean.Constructive.Cx.jg_nsq_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq_close

/-- info: 'TDLean.Constructive.Cx.jg_abs_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_abs_le1

/-- info: 'TDLean.Constructive.Cx.jg_abs_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_abs_le2

/-- info: 'TDLean.Constructive.Cx.jg_mono_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_mono_lim

/-- info: 'TDLean.Constructive.Cx.jg_re_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_re_sq

/-- info: 'TDLean.Constructive.Cx.jg_mono_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_mono_of

/-- info: 'TDLean.Constructive.Cx.jensen_rh_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_rh_of
