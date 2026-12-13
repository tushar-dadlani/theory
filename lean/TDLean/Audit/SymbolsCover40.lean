/-
  TDLean.Audit.SymbolsCover40 -- axiom guards for `TDLean.Symbols.CoqCover40`
  (unnamed results of `03-symbol-triangle/`: CompositionIsCRT, TwoThreeBundle_CRT, fanoplanetriadic, GHS_self_triple). Tier L1.
-/
import TDLean.Symbols.CoqCover40

/-- info: 'TDLean.Symbols.CoqCover40.composition_conjuncts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.composition_conjuncts

/-- info: 'TDLean.Symbols.CoqCover40.axis_projection_invertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.axis_projection_invertible

/-- info: 'TDLean.Symbols.CoqCover40.n_fold_composition_exists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.n_fold_composition_exists

/-- info: 'TDLean.Symbols.CoqCover40.two_three_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.two_three_table

/-- info: 'TDLean.Symbols.CoqCover40.fano_triadic_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.fano_triadic_table

/-- info: 'TDLean.Symbols.CoqCover40.ghs_self_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover40.ghs_self_triple

