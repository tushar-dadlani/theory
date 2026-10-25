/-
  TDLean.Audit.ConstructiveWave409 -- axiom guards for: Constructive ladder -- W409: the arithmetic of the three-circles chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeBits

/-! ### Constructive ladder -- W409: the arithmetic of the three-circles chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gap_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gap_rec

/-- info: 'TDLean.Constructive.Cx.pw8_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw8_shift

/-- info: 'TDLean.Constructive.Cx.nat_step3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nat_step3

/-- info: 'TDLean.Constructive.Cx.phi_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_step

