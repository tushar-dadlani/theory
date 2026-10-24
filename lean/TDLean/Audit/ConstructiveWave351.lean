/-
  TDLean.Audit.ConstructiveWave351 -- axiom guards for: Constructive ladder -- W351: EF11j, zeta'/zeta near Re s = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogdNear1

/-! ### Constructive ladder -- W351: EF11j, zeta'/zeta near Re s = 1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zlogd_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlogd_near1
