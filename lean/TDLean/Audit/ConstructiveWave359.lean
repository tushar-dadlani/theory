/-
  TDLean.Audit.ConstructiveWave359 -- axiom guards for: Constructive ladder -- W359: EF11r, the explicit formula on
  the contour topped by the Landau line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFPsiL

/-! ### Constructive ladder -- W359: EF11r, the explicit formula on the Landau contour

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psi1_explicit_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_explicit_L

/-- info: 'TDLean.Constructive.Cx.left_side_Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_side_Y

/-- info: 'TDLean.Constructive.Cx.fz_agreeB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_agreeB

/-- info: 'TDLean.Constructive.Cx.yLs_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yLs_lt
