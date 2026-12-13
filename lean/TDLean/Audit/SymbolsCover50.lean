/-
  TDLean.Audit.SymbolsCover50 -- axiom guards for `TDLean.Symbols.CoqCover50`
  (unnamed results of `05-higher-symbols/` `AxisSymbolCounts.v`, `SevenSymbolInvariant.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover50

/-- info: 'TDLean.Symbols.CoqCover50.axis_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.axis_tables

/-- info: 'TDLean.Symbols.CoqCover50.axis_counts_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.axis_counts_prime

/-- info: 'TDLean.Symbols.CoqCover50.seven_dim_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.seven_dim_tables

/-- info: 'TDLean.Symbols.CoqCover50.seven_all_distinct'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.seven_all_distinct'

/-- info: 'TDLean.Symbols.CoqCover50.seven_compose_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.seven_compose_tables

/-- info: 'TDLean.Symbols.CoqCover50.seven_point_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.seven_point_facts

/-- info: 'TDLean.Symbols.CoqCover50.isPrimeV_of_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover50.isPrimeV_of_bounded
