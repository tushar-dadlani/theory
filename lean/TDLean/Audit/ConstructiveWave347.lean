/-
  TDLean.Audit.ConstructiveWave347 -- axiom guards for: Constructive ladder -- W347: EF11f, G'/G through zeta'/zeta, reflected.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftLogd

/-! ### Constructive ladder -- W347: EF11f, G'/G through zeta'/zeta, reflected

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.GT_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_logd

/-- info: 'TDLean.Constructive.Cx.zeta_logd_refl_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logd_refl_bd
