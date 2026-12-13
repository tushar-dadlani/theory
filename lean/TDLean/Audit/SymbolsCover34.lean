/-
  TDLean.Audit.SymbolsCover34 -- axiom guards for `TDLean.Symbols.CoqCover34`
  (unnamed results of `03-symbol-triangle/three_proofs.v / three_proofs_1.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover34

/-! ### `03-symbol-triangle/three_proofs.v / three_proofs_1.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover34.tower_block' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover34.tower_block

/-- info: 'TDLean.Symbols.CoqCover34.plane_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover34.plane_block

/-- info: 'TDLean.Symbols.CoqCover34.fixed_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover34.fixed_block
