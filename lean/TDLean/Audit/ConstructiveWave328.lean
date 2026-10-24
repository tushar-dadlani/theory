/-
  TDLean.Audit.ConstructiveWave328 -- axiom guards for: Constructive ladder -- W328: EF9d, the boundary of the left rectangle, side by side.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBlocks4

/-! ### Constructive ladder -- W328: EF9d, the boundary of the left rectangle, side by side

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.join_gen2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.join_gen2

/-- info: 'TDLean.Constructive.Cx.left_side_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_side_bd

/-- info: 'TDLean.Constructive.Cx.right_hi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_hi_bd

/-- info: 'TDLean.Constructive.Cx.right_lo_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_lo_bd
