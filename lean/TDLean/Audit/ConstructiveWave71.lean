/-
  TDLean.Audit.ConstructiveWave71 -- axiom guards for: Constructive ladder --
  `Φ` continued to the line `Re s = 1` away from `s = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiCont

/-! ### Constructive ladder -- `Φ_C = −ζ_C'/ζ_C − R`; `Φ_C = Φ` on `Re s > 1`; `Φ` near `1 + it`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Rh_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rh_eqv

/-- info: 'TDLean.Constructive.Cx.PhiC_eq_Phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiC_eq_Phi

/-- info: 'TDLean.Constructive.Cx.rhalf_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhalf_near

/-- info: 'TDLean.Constructive.Cx.lineL_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineL_pos

/-- info: 'TDLean.Constructive.Cx.near_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_rate

/-- info: 'TDLean.Constructive.Cx.apart_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_near

/-- info: 'TDLean.Constructive.Cx.PhiNear_eq_Phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiNear_eq_Phi
