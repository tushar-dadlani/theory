/-
  TDLean.Audit.ConstructiveWave14 -- axiom guards for: Constructive ladder -- FTC, part 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.FTC1

/-! ### Constructive ladder -- the fundamental theorem of calculus, part 1: `(∫ₐˣ f)' = f`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.RS_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS_concat

/-- info: 'TDLean.Constructive.count_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.count_eqv

/-- info: 'TDLean.Constructive.R.integral_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_add

/-- info: 'TDLean.Constructive.R.integral_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_local

/-- info: 'TDLean.Constructive.R.integral_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_congr

/-- info: 'TDLean.Constructive.R.ftc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftc1
