/-
  TDLean.Audit.ConstructiveWave106 -- axiom guards for: Constructive ladder --
  one step of the integral of (theta(u) - u) u^(-s-1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTailBound

/-! ### Constructive ladder -- the step integral in closed form and its bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tder_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tder_eq

/-- info: 'TDLean.Constructive.Cx.tint_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_ftc

/-- info: 'TDLean.Constructive.R.integral_abs_le_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_abs_le_R

/-- info: 'TDLean.Constructive.Cx.intI_bound_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_bound_R

/-- info: 'TDLean.Constructive.Cx.uc_of_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_of_hasDerivR

/-- info: 'TDLean.Constructive.Cx.tint_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_uc

/-- info: 'TDLean.Constructive.Cx.upow_bd_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_bd_re

/-- info: 'TDLean.Constructive.Cx.rpow_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_shift

/-- info: 'TDLean.Constructive.Cx.tcl_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcl_bound
