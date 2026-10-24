/-
  TDLean.Audit.ConstructiveWave326 -- axiom guards for: Constructive ladder -- W326: EF9b, the explicit-formula integrand on the sides of one box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBlocks2

/-! ### Constructive ladder -- W326: EF9b, the explicit-formula integrand on the sides of one box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.box_hlf_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_hlf_bd

/-- info: 'TDLean.Constructive.Cx.stack_hlf_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stack_hlf_bd
