/-
  TDLean.Audit.ConstructiveWave324 -- axiom guards for: Constructive ladder -- W324: EF8b, the reflection |zeta(s)| from |zeta(1-s)| with a height-independent constant.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFRefl

/-! ### Constructive ladder -- W324: EF8b, the reflection |zeta(s)| from |zeta(1-s)| with a height-independent constant

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.le_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_cancel

/-- info: 'TDLean.Constructive.Cx.refl_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_sharp
