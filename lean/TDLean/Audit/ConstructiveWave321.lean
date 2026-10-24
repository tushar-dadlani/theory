/-
  TDLean.Audit.ConstructiveWave321 -- axiom guards for: Constructive ladder -- W321: explicit formula EF7d-f, the two contours agree on Re s = 9/8.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFJoin2

/-! ### Constructive ladder -- W321: explicit formula EF7d-f, the two contours agree on Re s = 9/8

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.contour_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contour_sub

/-- info: 'TDLean.Constructive.Cx.rright_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rright_zero

/-- info: 'TDLean.Constructive.Cx.fz_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_agree
