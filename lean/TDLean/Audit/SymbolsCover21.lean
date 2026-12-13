/-
  TDLean.Audit.SymbolsCover21 -- axiom guards for `TDLean.Symbols.CoqCover21`
  (unnamed Coq results of `03-symbol-triangle/`, agSL fork B). Tier L1 or fewer.
-/
import TDLean.Symbols.CoqCover21

/-- info: 'TDLean.Symbols.CoqCover21.projection_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover21.projection_table

/-- info: 'TDLean.Symbols.CoqCover21.prisms_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover21.prisms_table

/-- info: 'TDLean.Symbols.CoqCover21.pow_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover21.pow_facts

/-- info: 'TDLean.Symbols.CoqCover21.spectral_collapse_and_focal_convergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover21.spectral_collapse_and_focal_convergence

