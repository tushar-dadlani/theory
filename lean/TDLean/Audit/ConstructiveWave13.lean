/-
  TDLean.Audit.ConstructiveWave13 -- axiom guards for: Constructive ladder -- the integral of a
  uniformly continuous function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Integral

/-! ### Constructive ladder -- the integral of a uniformly continuous function, as a real

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sumR_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_nest

/-- info: 'TDLean.Constructive.R.UCOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.UCOn

/-- info: 'TDLean.Constructive.R.RS_refine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS_refine

/-- info: 'TDLean.Constructive.R.RS_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS_close

/-- info: 'TDLean.Constructive.wmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.wmax

/-- info: 'TDLean.Constructive.R.near_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.near_of_le

/-- info: 'TDLean.Constructive.R.intSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.intSeq

/-- info: 'TDLean.Constructive.R.integral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral

/-- info: 'TDLean.Constructive.R.integral_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_spec

/-- info: 'TDLean.Constructive.R.integral_eq_of_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_eq_of_deriv
