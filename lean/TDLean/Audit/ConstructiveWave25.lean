/-
  TDLean.Audit.ConstructiveWave25 -- axiom guards for: Constructive ladder -- double angles and
  differences.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.TrigId

/-! ### Constructive ladder -- trigonometric identities

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sin_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_two

/-- info: 'TDLean.Constructive.R.cos_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_two

/-- info: 'TDLean.Constructive.R.cos_two_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_two_cos

/-- info: 'TDLean.Constructive.R.cos_two_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_two_sin

/-- info: 'TDLean.Constructive.R.cos_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_sub

/-- info: 'TDLean.Constructive.R.sin_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_sub
