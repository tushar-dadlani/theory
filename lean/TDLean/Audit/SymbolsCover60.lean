/-
  TDLean.Audit.SymbolsCover60 -- axiom guards for `TDLean.Symbols.CoqCover60` (unnamed
  results of `05-higher-symbols/`). Tier L1.
-/
import TDLean.Symbols.CoqCover60

/-- info: 'TDLean.Symbols.CoqCover60.top_down_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.top_down_tables

/-- info: 'TDLean.Symbols.CoqCover60.init_decidable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.init_decidable

/-- info: 'TDLean.Symbols.CoqCover60.well_formed_decidable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.well_formed_decidable

/-- info: 'TDLean.Symbols.CoqCover60.half_step_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.half_step_facts

/-- info: 'TDLean.Symbols.CoqCover60.embedding_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.embedding_facts

/-- info: 'TDLean.Symbols.CoqCover60.tower_cover' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.tower_cover

/-- info: 'TDLean.Symbols.CoqCover60.applyMap_eq_compose7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.applyMap_eq_compose7

/-- info: 'TDLean.Symbols.CoqCover60.sym9_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.sym9_tables

/-- info: 'TDLean.Symbols.CoqCover60.bridge_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover60.bridge_tables
