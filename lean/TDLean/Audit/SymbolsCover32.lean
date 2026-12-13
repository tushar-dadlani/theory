/-
  TDLean.Audit.SymbolsCover32 -- axiom guards for `TDLean.Symbols.CoqCover32`
  (unnamed results of `03-symbol-triangle/ThreeSymbolAlgebra.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover32

/-! ### `03-symbol-triangle/ThreeSymbolAlgebra.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover32.sym_div_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover32.sym_div_eq

/-- info: 'TDLean.Symbols.CoqCover32.sym_mod_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover32.sym_mod_eq

/-- info: 'TDLean.Symbols.CoqCover32.algebra_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover32.algebra_table

/-- info: 'TDLean.Symbols.CoqCover32.nat_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover32.nat_laws
