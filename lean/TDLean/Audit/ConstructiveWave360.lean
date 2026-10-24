/-
  TDLean.Audit.ConstructiveWave360 -- axiom guards for: Constructive ladder -- W360: no Mertens bound below 1/2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensHalf

/-! ### Constructive ladder -- W360: no Mertens bound below 1/2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.no_mertens_below_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_mertens_below_half

/-- info: 'TDLean.Constructive.Cx.zeta15_ge1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta15_ge1
