/-
  TDLean.Audit.ConstructiveWave346 -- axiom guards for: Constructive ladder -- W346: EF11e, the functional equation of xi'/xi.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiLogd

/-! ### Constructive ladder -- W346: EF11e, the functional equation of xi'/xi

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xi_logd_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logd_refl

/-- info: 'TDLean.Constructive.Cx.XiPD_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiPD_refl

/-- info: 'TDLean.Constructive.Cx.XiP_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiP_hasDeriv
