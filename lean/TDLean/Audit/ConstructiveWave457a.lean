/-
  TDLean.Audit.ConstructiveWave457a -- axiom guards for: W457a: cos lower bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCosLow

/-! ### W457a: cos lower bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.cos_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_low

