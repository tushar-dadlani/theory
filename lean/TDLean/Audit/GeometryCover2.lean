/-
  TDLean.Audit.GeometryCover2 -- axiom guards for TDLean.Geometry.CoqCover2
  (unnamed geometry-metric results, phase 2). Tier L1 or below
  (propext, Classical.choice, Quot.sound).
-/
import TDLean.Geometry.CoqCover2

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.coordNeg_involutive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.coordNeg_involutive

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.diamondMetric_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.diamondMetric_complete

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.diamond_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.diamond_table

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.unit_reflection_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.unit_reflection_involutive

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.reflection_fixed_point_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.reflection_fixed_point_lemma

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.half_step_is_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.half_step_is_fixed

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.unit_recovered_from_half_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.unit_recovered_from_half_step

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.build_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.build_chain

/-- info: 'TDLean.Geometry.CoqCover2.Diamond.DIAMOND_METRIC_RECOVERED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.Diamond.DIAMOND_METRIC_RECOVERED

/-- info: 'TDLean.Geometry.CoqCover2.EightyFour.globalMetric_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.EightyFour.globalMetric_complete

/-- info: 'TDLean.Geometry.CoqCover2.EightyFour.eighty_four_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover2.EightyFour.eighty_four_table
