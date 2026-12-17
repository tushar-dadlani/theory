/-
  TDLean.Audit.ConstructiveWave12 -- axiom guards for: Constructive ladder -- the fundamental
  theorem of calculus.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.FTC
import Mathlib.Tactic.Ring

/-! ### Constructive ladder -- the fundamental theorem of calculus, the integral as data

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sumR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR

/-- info: 'TDLean.Constructive.R.sumR_telescope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_telescope

/-- info: 'TDLean.Constructive.R.abs_sumR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sumR_le

/-- info: 'TDLean.Constructive.R.RS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS

/-- info: 'TDLean.Constructive.R.IsIntegralOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.IsIntegralOn

/-- info: 'TDLean.Constructive.pt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pt_le

/-- info: 'TDLean.Constructive.R.ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftc

/-- info: 'TDLean.Constructive.R.eqv_of_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_of_small

/-- info: 'TDLean.Constructive.R.integral_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_unique

/-- info: 'TDLean.Constructive.R.integral_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_exp
