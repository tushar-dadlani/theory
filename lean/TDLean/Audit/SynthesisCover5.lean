/-
  TDLean.Audit.SynthesisCover5 -- axiom guards for TDLean.Synthesis.CoqCover5
  (phase 2: unnamed Coq results of 06-synthesis/). Every theorem is at tier L1 or below.
-/
import TDLean.Synthesis.CoqCover5

/-- info: 'TDLean.Synthesis.CoqCover5.GHS.substrate_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.GHS.substrate_facts

/-- info: 'TDLean.Synthesis.CoqCover5.HardProblems.hp_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.HardProblems.hp_facts

/-- info: 'TDLean.Synthesis.CoqCover5.HardProblems.hp_observer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.HardProblems.hp_observer_unique

/-- info: 'TDLean.Synthesis.CoqCover5.HardProblems.dual_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.HardProblems.dual_facts

/-- info: 'TDLean.Synthesis.CoqCover5.HardProblems.fGap_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.HardProblems.fGap_decreasing

/-- info: 'TDLean.Synthesis.CoqCover5.HardProblems.hard_problems_are_one_theory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.HardProblems.hard_problems_are_one_theory

/-- info: 'TDLean.Synthesis.CoqCover5.Tautology.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Tautology.size_pos

/-- info: 'TDLean.Synthesis.CoqCover5.Tautology.preserves_id_comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Tautology.preserves_id_comp

/-- info: 'TDLean.Synthesis.CoqCover5.Tautology.symbols_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Tautology.symbols_table

/-- info: 'TDLean.Synthesis.CoqCover5.Lotus.lotus_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Lotus.lotus_table

/-- info: 'TDLean.Synthesis.CoqCover5.Lotus.universe_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Lotus.universe_lt

/-- info: 'TDLean.Synthesis.CoqCover5.Lotus.lotus_CIC_structural_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Lotus.lotus_CIC_structural_equivalence

/-- info: 'TDLean.Synthesis.CoqCover5.Final.three_things_suffice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Final.three_things_suffice

/-- info: 'TDLean.Synthesis.CoqCover5.Final.aimo3_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Final.aimo3_facts

/-- info: 'TDLean.Synthesis.CoqCover5.Complete.complete_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Complete.complete_basic

/-- info: 'TDLean.Synthesis.CoqCover5.Complete.complete_observer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Complete.complete_observer

/-- info: 'TDLean.Synthesis.CoqCover5.Complete.triple_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.Complete.triple_completeness

/-- info: 'TDLean.Synthesis.CoqCover5.SharingGHS.sharing_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover5.SharingGHS.sharing_table
