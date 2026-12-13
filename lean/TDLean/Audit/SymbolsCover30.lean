/-
  TDLean.Audit.SymbolsCover30 -- axiom guards for `TDLean.Symbols.CoqCover30`
  (unnamed results of `03-symbol-triangle/set3sym.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover30

/-! ### `03-symbol-triangle/set3sym.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover30.set3_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover30.set3_table
