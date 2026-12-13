/-
  TDLean.Audit.FoundationsCover7 -- axiom guards for TDLean.Foundations.CoqCover7
  (unnamed 00-foundations results, fork F3). Tier L1 or below.
-/
import TDLean.Foundations.CoqCover7

/-- info: 'TDLean.Foundations.CoqCover7.IS_limit_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.IS_limit_closed

/-- info: 'TDLean.Foundations.CoqCover7.three_things_suffice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.three_things_suffice

/-- info: 'TDLean.Foundations.CoqCover7.unfold_op_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.unfold_op_eq

/-- info: 'TDLean.Foundations.CoqCover7.map_absorbs_witness' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.map_absorbs_witness

/-- info: 'TDLean.Foundations.CoqCover7.the_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.the_contradiction

/-- info: 'TDLean.Foundations.CoqCover7.F_C_consistent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.F_C_consistent

/-- info: 'TDLean.Foundations.CoqCover7.collapse_advances_rank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.collapse_advances_rank

/-- info: 'TDLean.Foundations.CoqCover7.multiCollapse_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.multiCollapse_eq

/-- info: 'TDLean.Foundations.CoqCover7.multi_collapse_advances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.multi_collapse_advances

/-- info: 'TDLean.Foundations.CoqCover7.collapse_swap_symmetric' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.collapse_swap_symmetric

/-- info: 'TDLean.Foundations.CoqCover7.learning_with_collapse_is_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.learning_with_collapse_is_complete

/-- info: 'TDLean.Foundations.CoqCover7.CAS.non_repudiation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.CAS.non_repudiation

/-- info: 'TDLean.Foundations.CoqCover7.CAS.cross_party_reproducibility' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.CAS.cross_party_reproducibility

/-- info: 'TDLean.Foundations.CoqCover7.CAS.seeded_is_deterministic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.CAS.seeded_is_deterministic

/-- info: 'TDLean.Foundations.CoqCover7.CAS.seeded_cross_party_reproducibility' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.CAS.seeded_cross_party_reproducibility

/-- info: 'TDLean.Foundations.CoqCover7.btmorph_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.btmorph_eq

/-- info: 'TDLean.Foundations.CoqCover7.bt_left_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.bt_left_id

/-- info: 'TDLean.Foundations.CoqCover7.bt_right_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.bt_right_id

/-- info: 'TDLean.Foundations.CoqCover7.bt_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.bt_assoc

/-- info: 'TDLean.Foundations.CoqCover7.bt_product_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.bt_product_universal

/-- info: 'TDLean.Foundations.CoqCover7.bt_product_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.bt_product_unique

/-- info: 'TDLean.Foundations.CoqCover7.half_reveals_assumption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.half_reveals_assumption

/-- info: 'TDLean.Foundations.CoqCover7.absorb_removes_assumption' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.absorb_removes_assumption

/-- info: 'TDLean.Foundations.CoqCover7.absorb_adds_to_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.absorb_adds_to_domain

/-- info: 'TDLean.Foundations.CoqCover7.absorb_clears_half_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.absorb_clears_half_step

/-- info: 'TDLean.Foundations.CoqCover7.fully_absorbed_no_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.fully_absorbed_no_reveal

/-- info: 'TDLean.Foundations.CoqCover7.half_step_is_assumption_diagnostic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.half_step_is_assumption_diagnostic

/-- info: 'TDLean.Foundations.CoqCover7.OBSERVER_REVEALS_ALL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.OBSERVER_REVEALS_ALL

/-- info: 'TDLean.Foundations.CoqCover7.INSTABILITY_IS_UNAVOIDABLE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.INSTABILITY_IS_UNAVOIDABLE

/-- info: 'TDLean.Foundations.CoqCover7.PRACTICE_IS_THE_PATH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.PRACTICE_IS_THE_PATH

/-- info: 'TDLean.Foundations.CoqCover7.EVERYONE_TOUCHES_NONE_HOLDS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.EVERYONE_TOUCHES_NONE_HOLDS

/-- info: 'TDLean.Foundations.CoqCover7.OBSERVER_IS_UNSTABLE_EQUILIBRIUM_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.OBSERVER_IS_UNSTABLE_EQUILIBRIUM_false

/-- info: 'TDLean.Foundations.CoqCover7.OBSERVER_CANNOT_HOLD_ITSELF_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.OBSERVER_CANNOT_HOLD_ITSELF_false

/-- info: 'TDLean.Foundations.CoqCover7.OBSERVER_INSTABILITY_MASTER_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.OBSERVER_INSTABILITY_MASTER_false

/-- info: 'TDLean.Foundations.CoqCover7.wnat_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.wnat_empty

/-- info: 'TDLean.Foundations.CoqCover7.map_fixed_iff_on_G' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.map_fixed_iff_on_G

/-- info: 'TDLean.Foundations.CoqCover7.measurement_lives_on_Ray_G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.measurement_lives_on_Ray_G

/-- info: 'TDLean.Foundations.CoqCover7.norm_symmetric' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.norm_symmetric

/-- info: 'TDLean.Foundations.CoqCover7.prod_length_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.prod_length_eq

/-- info: 'TDLean.Foundations.CoqCover7.sq_gt_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.sq_gt_self

/-- info: 'TDLean.Foundations.CoqCover7.triadic_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.triadic_table

/-- info: 'TDLean.Foundations.CoqCover7.axis_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.axis_table

/-- info: 'TDLean.Foundations.CoqCover7.opposite_involutive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.opposite_involutive

/-- info: 'TDLean.Foundations.CoqCover7.sym7_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.sym7_cases

/-- info: 'TDLean.Foundations.CoqCover7.observer_position_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.observer_position_table

/-- info: 'TDLean.Foundations.CoqCover7.in_cons_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover7.in_cons_preserved
