/-
  TDLean.Audit.ConstructiveWave599 -- axiom guards for: Two-sided mean value comparison, chord inequality and trapezoid bound (W599).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeanValue2
import TDLean.Constructive.CxTrapezoid

/-! ### Two-sided mean value comparison, chord inequality and trapezoid bound (W599)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.mvPt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.mvPt_le

/-- info: 'TDLean.Constructive.Cx.R.cmp_steps2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.cmp_steps2

/-- info: 'TDLean.Constructive.Cx.R.mean_value_cmp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.mean_value_cmp2

/-- info: 'TDLean.Constructive.Cx.R.anti_of_deriv_nonpos2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.anti_of_deriv_nonpos2

/-- info: 'TDLean.Constructive.Cx.R.abs_le_of_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.abs_le_of_between

/-- info: 'TDLean.Constructive.Cx.R.chord_of_deriv_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.chord_of_deriv_mono

/-- info: 'TDLean.Constructive.Cx.R.pt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pt_ge

/-- info: 'TDLean.Constructive.Cx.R.pt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.pt_le

/-- info: 'TDLean.Constructive.Cx.R.RS_le_RS'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.RS_le_RS'

/-- info: 'TDLean.Constructive.Cx.R.integral_mono'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_mono'

/-- info: 'TDLean.Constructive.Cx.R.sq_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.sq_hasDeriv

/-- info: 'TDLean.Constructive.Cx.R.chord_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.chord_hasDeriv

/-- info: 'TDLean.Constructive.Cx.R.integral_le_trapezoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_le_trapezoid

