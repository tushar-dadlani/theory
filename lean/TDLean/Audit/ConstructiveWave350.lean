/-
  TDLean.Audit.ConstructiveWave350 -- axiom guards for: Constructive ladder -- W350: EF11i, G'/G bounded right of Re s = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFRightLogd

/-! ### Constructive ladder -- W350: EF11i, G'/G bounded right of Re s = 1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.right_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_logd
