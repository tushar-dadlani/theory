/-
  TDLean.Audit.ConstructiveWave353 -- axiom guards for: Constructive ladder -- W353: EF11l, G'/G on 1/(X+1) <= Re s <= 1/2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftGen

/-! ### Constructive ladder -- W353: EF11l, G'/G on 1/(X+1) <= Re s <= 1/2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.left_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_gen
