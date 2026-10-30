/-
  TDLean.Audit.ConstructiveWave600 -- axiom guards for: The derivative, monotonicity and trapezoid bound of the elementary theta (W600).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaDeriv

/-! ### The derivative, monotonicity and trapezoid bound of the elementary theta (W600)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.HasDerivOnPos.comp_pos' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.HasDerivOnPos.comp_pos

/-- info: 'TDLean.Constructive.Cx.vq_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vq_bound

/-- info: 'TDLean.Constructive.Cx.theta0R_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_hasDeriv

/-- info: 'TDLean.Constructive.Cx.R.le_of_mul_le_mul_pos' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_mul_le_mul_pos

/-- info: 'TDLean.Constructive.Cx.sq_invv_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_invv_mono

/-- info: 'TDLean.Constructive.Cx.atanF_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.atanF_anti

/-- info: 'TDLean.Constructive.Cx.theta0R'_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R'_mono

/-- info: 'TDLean.Constructive.Cx.lpi_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpi_le_two

/-- info: 'TDLean.Constructive.Cx.theta0R'_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R'_bound

/-- info: 'TDLean.Constructive.Cx.theta0R_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_lip

/-- info: 'TDLean.Constructive.Cx.R.ucOn_of_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ucOn_of_lip

/-- info: 'TDLean.Constructive.Cx.theta0R_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_ucOn

/-- info: 'TDLean.Constructive.Cx.theta0R_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_zero

/-- info: 'TDLean.Constructive.Cx.theta0R_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_bound

/-- info: 'TDLean.Constructive.Cx.theta0R_trapezoid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_trapezoid

