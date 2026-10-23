/-
  TDLean.Audit.ConstructiveWave310 -- axiom guards for: Constructive ladder -- W310: explicit formula EF6c, the residue formula for zeta on the box at height T with the lower bound discharged.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFGT
import TDLean.Constructive.CxEFZetaT

/-! ### Constructive ladder -- W310: explicit formula EF6c, the residue formula for zeta on the box at height T with the lower bound discharged

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.GT_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_zeta

/-- info: 'TDLean.Constructive.Cx.GT_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_low

/-- info: 'TDLean.Constructive.Cx.fat_of_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fat_of_near

/-- info: 'TDLean.Constructive.Cx.fatT_zone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fatT_zone

/-- info: 'TDLean.Constructive.Cx.fatT_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fatT_box

/-- info: 'TDLean.Constructive.Cx.boxT_edom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxT_edom

/-- info: 'TDLean.Constructive.Cx.GT_onBdT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_onBdT

/-- info: 'TDLean.Constructive.Cx.box_zeta_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_zeta_T
