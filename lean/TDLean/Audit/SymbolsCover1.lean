/-
  TDLean.Audit.SymbolsCover1 -- axiom guards for `TDLean.Symbols.CoqCover1`
  (phase 2: unnamed Coq results of `01-symbol-point/`). Tier L1.
-/
import TDLean.Symbols.CoqCover1

/-- info: 'TDLean.Symbols.CoqCover1.fixedPoint_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.fixedPoint_facts

/-- info: 'TDLean.Symbols.CoqCover1.vanishingUnit_tower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.vanishingUnit_tower

/-- info: 'TDLean.Symbols.CoqCover1.vanishingUnit_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.vanishingUnit_one

/-- info: 'TDLean.Symbols.CoqCover1.GSystem.at_fixed_point_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.GSystem.at_fixed_point_false

/-- info: 'TDLean.Symbols.CoqCover1.GSystem.vanishing_point_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.GSystem.vanishing_point_facts

/-- info: 'TDLean.Symbols.CoqCover1.set1_parts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover1.set1_parts

