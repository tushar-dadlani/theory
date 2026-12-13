/-
  TDLean.Audit.SymbolsCover24 -- axiom guards for `TDLean.Symbols.CoqCover24`
  (unnamed Coq results of `03-symbol-triangle/`, agSL fork B). Tier L1 or fewer.
-/
import TDLean.Symbols.CoqCover24

/-- info: 'TDLean.Symbols.CoqCover24.sym_or_eq_sym_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover24.sym_or_eq_sym_and

/-- info: 'TDLean.Symbols.CoqCover24.finite_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover24.finite_table

/-- info: 'TDLean.Symbols.CoqCover24.number_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover24.number_lines

