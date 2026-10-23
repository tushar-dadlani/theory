/-
  TDLean.Audit.ConstructiveWave312 -- axiom guards for: Constructive ladder -- W312: explicit formula EF6e, the residue formula for zeta at every height.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFAt

/-! ### Constructive ladder -- W312: explicit formula EF6e, the residue formula for zeta at every height

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.yZ_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yZ_q

/-- info: 'TDLean.Constructive.Cx.zeta_box_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_box_at
