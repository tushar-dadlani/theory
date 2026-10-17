/-
  TDLean.Audit.ConstructiveWave24 -- axiom guards for: Constructive ladder -- the mean value
  inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.MVI

/-! ### Constructive ladder -- the mean value inequality

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.mvPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mvPt

/-- info: 'TDLean.Constructive.R.mvPt_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mvPt_bound

/-- info: 'TDLean.Constructive.R.mvStep_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mvStep_small

/-- info: 'TDLean.Constructive.R.mv_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mv_steps

/-- info: 'TDLean.Constructive.R.mean_value_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mean_value_le

/-- info: 'TDLean.Constructive.R.const_of_deriv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.const_of_deriv_zero

/-- info: 'TDLean.Constructive.R.sin_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_lip

/-- info: 'TDLean.Constructive.R.cos_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_lip
