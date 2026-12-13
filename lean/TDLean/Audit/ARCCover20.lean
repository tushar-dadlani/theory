/-
  TDLean.Audit.ARCCover20 -- axiom guards for TDLean.ARC.CoqCover20
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover20

/-- info: 'TDLean.ARC.CoqCover20.ex_of_isSome' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.ex_of_isSome

/-- info: 'TDLean.ARC.CoqCover20.benchmark_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.benchmark_parses

/-- info: 'TDLean.ARC.CoqCover20.benchmark_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.benchmark_counts

/-- info: 'TDLean.ARC.CoqCover20.benchmark_stats' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.benchmark_stats

/-- info: 'TDLean.ARC.CoqCover20.component_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.component_parses

/-- info: 'TDLean.ARC.CoqCover20.component_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.component_table

/-- info: 'TDLean.ARC.CoqCover20.compositional_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.compositional_table

/-- info: 'TDLean.ARC.CoqCover20.compositional_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.compositional_parses

/-- info: 'TDLean.ARC.CoqCover20.taskC5_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.taskC5_assoc

/-- info: 'TDLean.ARC.CoqCover20.taskC4_rot90_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.taskC4_rot90_twice

/-- info: 'TDLean.ARC.CoqCover20.corpus_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.corpus_parses

/-- info: 'TDLean.ARC.CoqCover20.corpus_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.corpus_table

/-- info: 'TDLean.ARC.CoqCover20.mixed_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.mixed_table

/-- info: 'TDLean.ARC.CoqCover20.mixed_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.mixed_parses

/-- info: 'TDLean.ARC.CoqCover20.mixed_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.mixed_laws

/-- info: 'TDLean.ARC.CoqCover20.negative_parse_fails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.negative_parse_fails

/-- info: 'TDLean.ARC.CoqCover20.negative_parses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.negative_parses

/-- info: 'TDLean.ARC.CoqCover20.negative_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.negative_table

/-- info: 'TDLean.ARC.CoqCover20.negative_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.negative_general

/-- info: 'TDLean.ARC.CoqCover20.transpose_cost_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover20.transpose_cost_bound
