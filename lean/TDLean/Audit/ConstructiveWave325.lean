/-
  TDLean.Audit.ConstructiveWave325 -- axiom guards for: Constructive ladder -- W325: EF9a, rectangular building blocks for the boundary of the explicit formula.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBlocks

/-! ### Constructive ladder -- W325: EF9a, rectangular building blocks for the boundary of the explicit formula

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_bd

/-- info: 'TDLean.Constructive.Cx.vstack_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vstack_bd
