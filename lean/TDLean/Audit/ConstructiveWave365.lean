/-
  TDLean.Audit.ConstructiveWave365 -- axiom guards for: Constructive ladder -- W365: Landau at a root of the model.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFRoot

/-! ### Constructive ladder -- W365: Landau at a root of the model

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.point_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.point_root

/-- info: 'TDLean.Constructive.Cx.wsumL_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsumL_mid
