/-
  TDLean.Audit.ConstructiveWave399 -- axiom guards for: Constructive ladder -- W399: the integral of 1/|t| is a logarithm, by dyadic pieces.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDyadic

/-! ### Constructive ladder -- W399: the integral of 1/|t| is a logarithm, by dyadic pieces

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_piece

/-- info: 'TDLean.Constructive.Cx.dyad_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_piece

/-- info: 'TDLean.Constructive.Cx.dyad_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_pos

/-- info: 'TDLean.Constructive.Cx.dyad_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_neg

