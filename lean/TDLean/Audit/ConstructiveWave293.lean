/-
  TDLean.Audit.ConstructiveWave293 -- axiom guards for: Constructive ladder -- W293: Landau's inequality through a zero of zeta, and the 3-4-1 bound sigma - beta >= 4/K.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLandau

/-! ### Constructive ladder -- W293: Landau's inequality through a zero of zeta, and the 3-4-1 bound sigma - beta >= 4/K

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qh_alg

/-- info: 'TDLean.Constructive.Cx.logd_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_zero

/-- info: 'TDLean.Constructive.Cx.landau_341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.landau_341

