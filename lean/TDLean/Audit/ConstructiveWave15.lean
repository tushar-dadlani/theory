/-
  TDLean.Audit.ConstructiveWave15 -- axiom guards for: Constructive ladder -- the integral and FTC
  part 1 at real points.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.FTCReal

/-! ### Constructive ladder -- `∫ₐˣ f` at real `x`, and `(∫ₐˣ f)' = f` at real points

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.clampK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampK

/-- info: 'TDLean.Constructive.Q.clampK_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.clampK_eqv

/-- info: 'TDLean.Constructive.R.integral_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_abs_le

/-- info: 'TDLean.Constructive.R.Gq_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Gq_lip

/-- info: 'TDLean.Constructive.R.GrSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.GrSeq

/-- info: 'TDLean.Constructive.R.Gr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Gr

/-- info: 'TDLean.Constructive.R.Gr_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Gr_approx

/-- info: 'TDLean.Constructive.R.le_of_le_add_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_le_add_small

/-- info: 'TDLean.Constructive.R.abs_sub_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sub_reading

/-- info: 'TDLean.Constructive.R.ftcR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftcR

/-- info: 'TDLean.Constructive.R.Gr_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Gr_ofQ
