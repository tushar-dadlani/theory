/-
  TDLean.Audit.SynthesisCover2 -- axiom guards for TDLean.Synthesis.CoqCover2 (phase-2 accounting of
  unnamed 06-synthesis results). Every headline is at tier L1 or below.
-/
import TDLean.Synthesis.CoqCover2

/-- info: 'TDLean.Synthesis.CoqCover2.level2_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.level2_table

/-- info: 'TDLean.Synthesis.CoqCover2.level3_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.level3_table

/-- info: 'TDLean.Synthesis.CoqCover2.fixed_iff_diag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.fixed_iff_diag

/-- info: 'TDLean.Synthesis.CoqCover2.division_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.division_facts

/-- info: 'TDLean.Synthesis.CoqCover2.level5_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.level5_table

/-- info: 'TDLean.Synthesis.CoqCover2.level6_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.level6_table

/-- info: 'TDLean.Synthesis.CoqCover2.level7_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.level7_table

/-- info: 'TDLean.Synthesis.CoqCover2.bridge_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.bridge_table

/-- info: 'TDLean.Synthesis.CoqCover2.embed5to7_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.embed5to7_injective

/-- info: 'TDLean.Synthesis.CoqCover2.SYMBOLIC_REASONING_MASTER' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.SYMBOLIC_REASONING_MASTER

/-- info: 'TDLean.Synthesis.CoqCover2.capability_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.capability_table

/-- info: 'TDLean.Synthesis.CoqCover2.order_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.order_table

/-- info: 'TDLean.Synthesis.CoqCover2.observer_invariant_determines_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.observer_invariant_determines_state

/-- info: 'TDLean.Synthesis.CoqCover2.chatbot_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover2.chatbot_modes
