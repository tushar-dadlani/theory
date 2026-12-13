/-
  TDLean.Audit.SynthesisCover4 -- axiom guards for TDLean.Synthesis.CoqCover4
  (phase 2: unnamed Coq results of 06-synthesis/). Every theorem is at tier L1 or below.
-/
import TDLean.Synthesis.CoqCover4

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.abs_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.abs_table

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.boolOp_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.boolOp_table

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.int_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.int_table

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.bool_set_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.bool_set_laws

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.geo_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.geo_table

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.prop_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.prop_table

/-- info: 'TDLean.Synthesis.CoqCover4.Interpretation.one_theorem_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.Interpretation.one_theorem_all

/-- info: 'TDLean.Synthesis.CoqCover4.GapsClosing.observer_factorizes_effect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.GapsClosing.observer_factorizes_effect

/-- info: 'TDLean.Synthesis.CoqCover4.GapsClosing.tower_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.GapsClosing.tower_order

/-- info: 'TDLean.Synthesis.CoqCover4.GapsClosing.lt_succ_wellLocated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.GapsClosing.lt_succ_wellLocated

/-- info: 'TDLean.Synthesis.CoqCover4.GapsClosing.L_cause' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.GapsClosing.L_cause

/-- info: 'TDLean.Synthesis.CoqCover4.GapsClosing.four_gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.GapsClosing.four_gaps

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.frac_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.frac_bound

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.strata_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.strata_table

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.observer_unique_by_cause' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.observer_unique_by_cause

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.observer_generates_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.observer_generates_effect

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.cause_not_in_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.cause_not_in_effect

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.math_as_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.math_as_effect

/-- info: 'TDLean.Synthesis.CoqCover4.MathAsEffect.incompleteness_is_signature_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover4.MathAsEffect.incompleteness_is_signature_of_triple
