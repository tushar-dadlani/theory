/-
  TDLean.Audit.ConstructiveWave67 -- axiom guards for: Constructive ladder --
  the two routes to `−ζ'/ζ` agree: `G = L`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPathsAgree

/-! ### Constructive ladder -- `ζ` cancels on `Re s > 1`; `G = L`; `Φ + R = L`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cancel_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_alg

/-- info: 'TDLean.Constructive.Cx.zeta_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_cancel

/-- info: 'TDLean.Constructive.Cx.norm_sub_le_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_sub_le_mq

/-- info: 'TDLean.Constructive.Cx.G_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_eq_L

/-- info: 'TDLean.Constructive.Cx.Phi_R_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi_R_eq_L
