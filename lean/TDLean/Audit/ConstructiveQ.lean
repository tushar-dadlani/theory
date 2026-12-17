/-
  TDLean.Audit.ConstructiveQ -- axiom guards for the step-5 (A3 rationals) counterparts, the
  `<Area>.ConstructiveQ` modules. Every `…_constructive` declaration and every `QRat`
  definition is within [propext, Quot.sound]. The bridges back to `ℚ` (`…_of_constructive`,
  `…_ofRat`, `…_ofQ`, `of…`) go through `TDLean.NumberTheory.QRatBridge` and record
  `Classical.choice`, as the original statements do.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate module so that adding
  it does not re-elaborate the existing guards.
-/
import TDLean.Symbols.ConstructiveQ
import TDLean.Geometry.ConstructiveQ
import TDLean.Foundations.ConstructiveQ
import TDLean.Millennium.ConstructiveQ
import TDLean.NumberTheory.ConstructiveQ
import TDLean.Packages.ConstructiveQ
import TDLean.Complexity.ConstructiveQ
import TDLean.AIML.ConstructiveQ
import TDLean.ARC.ConstructiveQ
import TDLean.Biology.ConstructiveQ
set_option linter.style.longLine false


/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_uniquely_determined_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_uniquely_determined_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_uniquely_determined_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_uniquely_determined_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.WitnessesHalfStepQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.WitnessesHalfStepQ

/-- info: 'TDLean.Symbols.ConstructiveQ.ReflectionSymmetricQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.ReflectionSymmetricQ

/-- info: 'TDLean.Symbols.ConstructiveQ.witness_is_at_half_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.witness_is_at_half_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_baked_in_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_baked_in_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_until_kernel_empty_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_until_kernel_empty_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_dichotomy_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_dichotomy_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.witnessesHalfStep_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.witnessesHalfStep_ofRat

/-- info: 'TDLean.Symbols.ConstructiveQ.witness_is_at_half_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.witness_is_at_half_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_baked_in_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_baked_in_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_until_kernel_empty_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_until_kernel_empty_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_dichotomy_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_dichotomy_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.halfStepRecovery_literals_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.halfStepRecovery_literals_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.halfStepRecovery_literals_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.halfStepRecovery_literals_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.self_inverse_step_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.self_inverse_step_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.self_inverse_step_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.self_inverse_step_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.spectral_zero_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.spectral_zero_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.spectral_zero_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.spectral_zero_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_unique_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_unique_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.half_step_unique_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.half_step_unique_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.bisector_of_axes_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.bisector_of_axes_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.bisector_of_axes_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.bisector_of_axes_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.reflectQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.reflectQ

/-- info: 'TDLean.Symbols.ConstructiveQ.is_fixedQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.is_fixedQ

/-- info: 'TDLean.Symbols.ConstructiveQ.fixed_block_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.fixed_block_constructive

/-- info: 'TDLean.Symbols.ConstructiveQ.is_fixed_iff_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.is_fixed_iff_ofRat

/-- info: 'TDLean.Symbols.ConstructiveQ.fixed_block_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveQ.fixed_block_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.towerDepthQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.towerDepthQ

/-- info: 'TDLean.Geometry.ConstructiveQ.hopfVFQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.hopfVFQ

/-- info: 'TDLean.Geometry.ConstructiveQ.natCast_add_one_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.natCast_add_one_pos

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_depth_increasing_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_depth_increasing_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_below_disc_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_below_disc_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.hopf_vf_vanishes_at_fixed_point_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.hopf_vf_vanishes_at_fixed_point_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.hopf_vf_positive_below_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.hopf_vf_positive_below_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_depth_increasing_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_depth_increasing_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_below_disc_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_below_disc_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.hopf_vf_vanishes_at_fixed_point_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.hopf_vf_vanishes_at_fixed_point_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.hopf_vf_positive_below_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.hopf_vf_positive_below_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.unitReflectionQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.unitReflectionQ

/-- info: 'TDLean.Geometry.ConstructiveQ.unit_reflection_involutive_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.unit_reflection_involutive_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.reflection_fixed_point_lemma_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.reflection_fixed_point_lemma_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.half_step_is_fixed_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.half_step_is_fixed_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.unit_recovered_from_half_step_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.unit_recovered_from_half_step_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.build_chain_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.build_chain_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.DIAMOND_METRIC_RECOVERED_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.DIAMOND_METRIC_RECOVERED_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.unit_reflection_involutive_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.unit_reflection_involutive_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.reflection_fixed_point_lemma_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.reflection_fixed_point_lemma_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.half_step_is_fixed_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.half_step_is_fixed_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.unit_recovered_from_half_step_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.unit_recovered_from_half_step_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.build_chain_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.build_chain_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.DIAMOND_METRIC_RECOVERED_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.DIAMOND_METRIC_RECOVERED_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.manifold_chart_bounds_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.manifold_chart_bounds_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.manifold_chart_bounds_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.manifold_chart_bounds_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.classifyQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classifyQ

/-- info: 'TDLean.Geometry.ConstructiveQ.classify_cause_zone_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classify_cause_zone_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.classify_effect_zone_not_cause_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classify_effect_zone_not_cause_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.CLASSIFY_EXHAUSTIVE_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.CLASSIFY_EXHAUSTIVE_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.ofDepthMC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.ofDepthMC

/-- info: 'TDLean.Geometry.ConstructiveQ.classify_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classify_ofQ

/-- info: 'TDLean.Geometry.ConstructiveQ.classify_cause_zone_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classify_cause_zone_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.classify_effect_zone_not_cause_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.classify_effect_zone_not_cause_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.CLASSIFY_EXHAUSTIVE_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.CLASSIFY_EXHAUSTIVE_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.towerChartQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.towerChartQ

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_covers_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_covers_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.towerChart_disjoint_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.towerChart_disjoint_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.towerChart_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.towerChart_ofRat

/-- info: 'TDLean.Geometry.ConstructiveQ.tower_covers_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.tower_covers_of_constructive

/-- info: 'TDLean.Geometry.ConstructiveQ.towerChart_disjoint_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.ConstructiveQ.towerChart_disjoint_of_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.revealsAssumptionQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.revealsAssumptionQ

/-- info: 'TDLean.Foundations.ConstructiveQ.half_reveals_assumption_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.half_reveals_assumption_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.absorb_clears_half_step_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.absorb_clears_half_step_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.fully_absorbed_no_reveal_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.fully_absorbed_no_reveal_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.half_step_is_assumption_diagnostic_constructive' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.half_step_is_assumption_diagnostic_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.revealsAssumption_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.revealsAssumption_ofRat

/-- info: 'TDLean.Foundations.ConstructiveQ.half_reveals_assumption_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.half_reveals_assumption_of_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.absorb_clears_half_step_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.absorb_clears_half_step_of_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.fully_absorbed_no_reveal_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.fully_absorbed_no_reveal_of_constructive

/-- info: 'TDLean.Foundations.ConstructiveQ.half_step_is_assumption_diagnostic_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveQ.half_step_is_assumption_diagnostic_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveQ.eulerZeta_facts_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveQ.eulerZeta_facts_constructive

/-- info: 'TDLean.Millennium.ConstructiveQ.eulerZeta_facts_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveQ.eulerZeta_facts_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_in_intervalQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_in_intervalQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_interval_table_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_interval_table_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpointQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpointQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_between_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_between_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_pos_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_pos_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_le_1_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_le_1_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_density_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_density_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_interval_equiv_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_interval_equiv_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_interval_eq_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_interval_eq_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_in_interval_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_in_interval_ofRat

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_ofRat

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_interval_table_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_interval_table_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_between_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_between_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_pos_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_pos_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_midpoint_le_1_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_midpoint_le_1_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.q_density_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.q_density_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.midQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.midQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.widthQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.widthQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unitIQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unitIQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisectQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisectQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisectNQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisectNQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.pow2QQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.pow2QQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_midpoint_is_half_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_midpoint_is_half_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_width_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_width_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisect_halves_width_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisect_halves_width_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.pow2_Q_pos_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.pow2_Q_pos_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.pow2QQ_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.pow2QQ_ne_zero

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisect_n_width_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisect_n_width_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_bisection_width_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_bisection_width_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.binary_search_of_mathematics_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.binary_search_of_mathematics_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.natCast_two_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.natCast_two_mul

/-- info: 'TDLean.NumberTheory.ConstructiveQ.natCast_two_mul_add_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.natCast_two_mul_add_one

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisectN_dyadic_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisectN_dyadic_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.midpoint_is_dyadic_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.midpoint_is_dyadic_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.toQInterval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.toQInterval

/-- info: 'TDLean.NumberTheory.ConstructiveQ.ofQInterval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.ofQInterval

/-- info: 'TDLean.NumberTheory.ConstructiveQ.toQInterval_ofQInterval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.toQInterval_ofQInterval

/-- info: 'TDLean.NumberTheory.ConstructiveQ.mid_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.mid_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.width_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.width_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisect_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisect_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisectN_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisectN_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.pow2Q_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.pow2Q_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unitI_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unitI_ofQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_midpoint_is_half_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_midpoint_is_half_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_width_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_width_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisect_halves_width_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisect_halves_width_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.pow2_Q_pos_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.pow2_Q_pos_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisect_n_width_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisect_n_width_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.unit_bisection_width_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.unit_bisection_width_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.binary_search_of_mathematics_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.binary_search_of_mathematics_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.bisectN_dyadic_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.bisectN_dyadic_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.midpoint_is_dyadic_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.midpoint_is_dyadic_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_addition_associative_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_addition_associative_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_multiplication_associative_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_multiplication_associative_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_addition_commutative_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_addition_commutative_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.tdfloat_distributive_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.tdfloat_distributive_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.tdfloat_all_groupings_equal_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.tdfloat_all_groupings_equal_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.decimal_sums_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.decimal_sums_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.ieee_vs_tdfloat_structural_difference_constructive' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.ieee_vs_tdfloat_structural_difference_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.IsDyadicQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.IsDyadicQ

/-- info: 'TDLean.NumberTheory.ConstructiveQ.isDyadicQ_ofInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.isDyadicQ_ofInt

/-- info: 'TDLean.NumberTheory.ConstructiveQ.den_mul_eq_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.den_mul_eq_num

/-- info: 'TDLean.NumberTheory.ConstructiveQ.forall_lt_or_exists_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.forall_lt_or_exists_not

/-- info: 'TDLean.NumberTheory.ConstructiveQ.ieee_add_not_associative_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.ieee_add_not_associative_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_addition_associative_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_addition_associative_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_multiplication_associative_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_multiplication_associative_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.Q_addition_commutative_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.Q_addition_commutative_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.tdfloat_distributive_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.tdfloat_distributive_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.tdfloat_all_groupings_equal_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.tdfloat_all_groupings_equal_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.decimal_sums_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.decimal_sums_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.ieee_vs_tdfloat_structural_difference_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.ieee_vs_tdfloat_structural_difference_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.isDyadic_ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.isDyadic_ofRat

/-- info: 'TDLean.NumberTheory.ConstructiveQ.ieee_add_not_associative_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.ieee_add_not_associative_of_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.two_pow_mod_five' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.two_pow_mod_five

/-- info: 'TDLean.NumberTheory.ConstructiveQ.one_tenth_not_dyadic_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.one_tenth_not_dyadic_constructive

/-- info: 'TDLean.NumberTheory.ConstructiveQ.one_tenth_not_dyadic_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveQ.one_tenth_not_dyadic_of_constructive

/-- info: 'TDLean.Packages.ConstructiveQ.DepthQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.DepthQ

/-- info: 'TDLean.Packages.ConstructiveQ.natCast_add_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.natCast_add_two

/-- info: 'TDLean.Packages.ConstructiveQ.towerQ_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.towerQ_pos

/-- info: 'TDLean.Packages.ConstructiveQ.towerQ_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.towerQ_le_one

/-- info: 'TDLean.Packages.ConstructiveQ.towerQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.towerQ

/-- info: 'TDLean.Packages.ConstructiveQ.triple_depths_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.triple_depths_constructive

/-- info: 'TDLean.Packages.ConstructiveQ.zone_partition_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.zone_partition_constructive

/-- info: 'TDLean.Packages.ConstructiveQ.ofTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.ofTriple

/-- info: 'TDLean.Packages.ConstructiveQ.tower_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.tower_ofQ

/-- info: 'TDLean.Packages.ConstructiveQ.triple_depths_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveQ.triple_depths_of_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.DepthQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.DepthQ

/-- info: 'TDLean.Complexity.ConstructiveQ.discPointQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.discPointQ

/-- info: 'TDLean.Complexity.ConstructiveQ.gaugeCircQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.gaugeCircQ

/-- info: 'TDLean.Complexity.ConstructiveQ.InEffectZoneQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.InEffectZoneQ

/-- info: 'TDLean.Complexity.ConstructiveQ.PEqualsNPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.PEqualsNPQ

/-- info: 'TDLean.Complexity.ConstructiveQ.disc_always_effect_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.disc_always_effect_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.pnpBoundary_P_equals_NP_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.pnpBoundary_P_equals_NP_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.pnpBoundary_all_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.pnpBoundary_all_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.ofDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.ofDepth

/-- info: 'TDLean.Complexity.ConstructiveQ.inEffectZone_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.inEffectZone_ofQ

/-- info: 'TDLean.Complexity.ConstructiveQ.ofDepth_discPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.ofDepth_discPoint

/-- info: 'TDLean.Complexity.ConstructiveQ.disc_always_effect_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.disc_always_effect_of_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.pnpBoundary_P_equals_NP_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.pnpBoundary_P_equals_NP_of_constructive

/-- info: 'TDLean.Complexity.ConstructiveQ.pnpBoundary_all_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveQ.pnpBoundary_all_of_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.agent_pipeline_literals_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.agent_pipeline_literals_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.agent_pipeline_literals_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.agent_pipeline_literals_of_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.generators_bounded_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.generators_bounded_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.generators_bounded_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.generators_bounded_of_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.OnGridQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.OnGridQ

/-- info: 'TDLean.AIML.ConstructiveQ.grid_closed_under_update_false_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.grid_closed_under_update_false_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.ofInt_pow_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.ofInt_pow_ten

/-- info: 'TDLean.AIML.ConstructiveQ.grid_update_fine_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.grid_update_fine_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.onGrid_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.onGrid_ofQ

/-- info: 'TDLean.AIML.ConstructiveQ.grid_closed_under_update_false_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.grid_closed_under_update_false_of_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.grid_update_fine_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.grid_update_fine_of_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.observer_approaches_vanishing_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.observer_approaches_vanishing_constructive

/-- info: 'TDLean.AIML.ConstructiveQ.observer_approaches_vanishing_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveQ.observer_approaches_vanishing_of_constructive

/-- info: 'TDLean.ARC.ConstructiveQ.coordsQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveQ.coordsQ

/-- info: 'TDLean.ARC.ConstructiveQ.coords_sorted_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveQ.coords_sorted_constructive

/-- info: 'TDLean.ARC.ConstructiveQ.coords_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveQ.coords_ofQ

/-- info: 'TDLean.ARC.ConstructiveQ.coords_sorted_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveQ.coords_sorted_of_constructive

/-- info: 'TDLean.Biology.ConstructiveQ.identifyTargetQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.identifyTargetQ

/-- info: 'TDLean.Biology.ConstructiveQ.runPipelineQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.runPipelineQ

/-- info: 'TDLean.Biology.ConstructiveQ.pipeline_no_hallucination_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.pipeline_no_hallucination_constructive

/-- info: 'TDLean.Biology.ConstructiveQ.pipeline_honest_routing_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.pipeline_honest_routing_constructive

/-- info: 'TDLean.Biology.ConstructiveQ.ofPhenotype' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.ofPhenotype

/-- info: 'TDLean.Biology.ConstructiveQ.identifyTarget_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.identifyTarget_ofQ

/-- info: 'TDLean.Biology.ConstructiveQ.runPipeline_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.runPipeline_ofQ

/-- info: 'TDLean.Biology.ConstructiveQ.pipeline_no_hallucination_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.pipeline_no_hallucination_of_constructive

/-- info: 'TDLean.Biology.ConstructiveQ.pipeline_honest_routing_of_constructive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveQ.pipeline_honest_routing_of_constructive

