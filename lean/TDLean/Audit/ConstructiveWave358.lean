/-
  TDLean.Audit.ConstructiveWave358 -- axiom guards for: Constructive ladder -- W358: EF11q, the integrand on the pieces.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFPieces

/-! ### Constructive ladder -- W358: EF11q, the integrand on the pieces

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.top_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_pt

/-- info: 'TDLean.Constructive.Cx.left_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_pt

/-- info: 'TDLean.Constructive.Cx.right_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_pt
