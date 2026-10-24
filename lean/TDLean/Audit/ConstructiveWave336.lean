/-
  TDLean.Audit.ConstructiveWave336 -- axiom guards for: Constructive ladder -- W336: EF10e, the zeta line with Landau's bound for the model.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaBelow2

/-! ### Constructive ladder -- W336: EF10e, the zeta line with Landau's bound for the model

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_below2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_below2
