/-
  TDLean.Audit.ConstructiveWave349 -- axiom guards for: Constructive ladder -- W349: EF11h, G'/G at s through the reflection.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftPt

/-! ### Constructive ladder -- W349: EF11h, G'/G at s through the reflection

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.left_logd_glue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_logd_glue
