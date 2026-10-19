/-
  TDLean.Audit.ConstructiveWave141 -- axiom guards for: Constructive ladder --
  the `θ` transformation in the Mellin variables.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTheta3

/-- info: 'TDLean.Constructive.Cx.qt_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_pt

/-- info: 'TDLean.Constructive.Cx.inv_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_lo

/-- info: 'TDLean.Constructive.Cx.cB_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cB_eqv

/-- info: 'TDLean.Constructive.Cx.exp_two_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_two_bounds

/-- info: 'TDLean.Constructive.Cx.half_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_abs

/-- info: 'TDLean.Constructive.Cx.half_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_add

/-- info: 'TDLean.Constructive.Cx.qt_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_dbound

/-- info: 'TDLean.Constructive.Cx.theta_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_u
