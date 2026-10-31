/-
  TDLean.Audit.ConstructiveWave630 -- axiom guards for: the Gamma factor along a horizontal side (W630).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamSideH

/-! ### the Gamma factor along a horizontal side (W630)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gf_side_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_side_h

