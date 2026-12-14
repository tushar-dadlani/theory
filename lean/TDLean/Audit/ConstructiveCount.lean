/-
  TDLean.Audit.ConstructiveCount -- axiom guards for the step-4 counterparts of the 62
  'B-stmt' rows (TDLean/<Area>/ConstructiveCount.lean). Every foo_constructive (and its
  helper definitions) is within [propext, Quot.sound]; the foo_of_constructive bridges and the
  equations with the original definitions use Classical.choice, as the originals do.
-/
import TDLean.AIML.ConstructiveCount
import TDLean.ARC.ConstructiveCount
import TDLean.Biology.ConstructiveCount
import TDLean.Category.ConstructiveCount
import TDLean.Complexity.ConstructiveCount
import TDLean.Core.ConstructiveCount
import TDLean.Experiments.ConstructiveCount
import TDLean.Millennium.ConstructiveCount
import TDLean.Packages.ConstructiveCount
import TDLean.Spectral.ConstructiveCount
import TDLean.Symbols.ConstructiveCount

/-! ### Constructive counterparts of the B-stmt rows (step 4)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.ConstructiveCount.card_point_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ConstructiveCount.card_point_of_constructive

/-- info: 'TDLean.AIML.ConstructiveCount.field_balanced_constructive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveCount.field_balanced_constructive

/-- info: 'TDLean.AIML.ConstructiveCount.crt_six_constructive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveCount.crt_six_constructive

/-- info: 'TDLean.AIML.ConstructiveCount.field_balanced_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveCount.field_balanced_of_constructive

/-- info: 'TDLean.AIML.ConstructiveCount.crt_six_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveCount.crt_six_of_constructive

/-- info: 'TDLean.ARC.ConstructiveCount.carriers_distinct_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveCount.carriers_distinct_constructive

/-- info: 'TDLean.ARC.ConstructiveCount.carriers_distinct_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveCount.carriers_distinct_of_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.stop_codons_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.stop_codons_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.middle_rule_count_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.middle_rule_count_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.wobble_safe_count_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.wobble_safe_count_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.stop_codons_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.stop_codons_of_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.middle_rule_count_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.middle_rule_count_of_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.wobble_safe_count_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.wobble_safe_count_of_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.ordCount' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.ordCount

/-- info: 'TDLean.Biology.ConstructiveCount.lt_length_of_signAt_ordered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.lt_length_of_signAt_ordered

/-- info: 'TDLean.Biology.ConstructiveCount.iso_parts'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.iso_parts'

/-- info: 'TDLean.Biology.ConstructiveCount.ordCount_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.ordCount_le

/-- info: 'TDLean.Biology.ConstructiveCount.isoInvariant_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.isoInvariant_constructive

/-- info: 'TDLean.Biology.ConstructiveCount.card_ordPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.card_ordPos

/-- info: 'TDLean.Biology.ConstructiveCount.isoInvariant_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.ConstructiveCount.isoInvariant_of_constructive

/-- info: 'TDLean.Category.ConstructiveCount.bihom_count_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveCount.bihom_count_constructive

/-- info: 'TDLean.Category.ConstructiveCount.bihom_count_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveCount.bihom_count_of_constructive

/-- info: 'TDLean.Complexity.ConstructiveCount.clause_card_seven_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveCount.clause_card_seven_constructive

/-- info: 'TDLean.Complexity.ConstructiveCount.clause_card_seven_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveCount.clause_card_seven_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_ext_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_ext_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_zero_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_zero_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_le_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_le_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_nonneg_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_nonneg_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_split_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_split_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_two_points_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_two_points_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_eq_sumRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_eq_sumRange

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_ext_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_ext_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_zero_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_zero_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_le_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_le_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_nonneg_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_nonneg_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_split_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_split_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.gsum_two_points_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.gsum_two_points_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.radiusC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.radiusC

/-- info: 'TDLean.Experiments.ConstructiveCount.stabilityC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.stabilityC

/-- info: 'TDLean.Experiments.ConstructiveCount.IsOrderedC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.IsOrderedC

/-- info: 'TDLean.Experiments.ConstructiveCount.specC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.specC

/-- info: 'TDLean.Experiments.ConstructiveCount.PredictsOrderC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.PredictsOrderC

/-- info: 'TDLean.Experiments.ConstructiveCount.spec_length_radius_nonneg_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.spec_length_radius_nonneg_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.tridiag_radius_interior_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.tridiag_radius_interior_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.tridiag_stability_interior_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.tridiag_stability_interior_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.rank_invariance_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.rank_invariance_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.threshold_shift_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.threshold_shift_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.stability_antitone_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.stability_antitone_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.more_contacts_lowers_stability_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.more_contacts_lowers_stability_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.predictsOrder_not_vacuous_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.predictsOrder_not_vacuous_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.demo_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.demo_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.radius_eq_radiusC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.radius_eq_radiusC

/-- info: 'TDLean.Experiments.ConstructiveCount.stability_eq_stabilityC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.stability_eq_stabilityC

/-- info: 'TDLean.Experiments.ConstructiveCount.isOrdered_iff_isOrderedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.isOrdered_iff_isOrderedC

/-- info: 'TDLean.Experiments.ConstructiveCount.spec_eq_specC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.spec_eq_specC

/-- info: 'TDLean.Experiments.ConstructiveCount.predictsOrder_iff_predictsOrderC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.predictsOrder_iff_predictsOrderC

/-- info: 'TDLean.Experiments.ConstructiveCount.spec_length_radius_nonneg_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.spec_length_radius_nonneg_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.tridiag_radius_interior_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.tridiag_radius_interior_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.tridiag_stability_interior_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.tridiag_stability_interior_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.rank_invariance_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.rank_invariance_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.threshold_shift_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.threshold_shift_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.stability_antitone_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.stability_antitone_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.more_contacts_lowers_stability_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.more_contacts_lowers_stability_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.predictsOrder_not_vacuous_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.predictsOrder_not_vacuous_of_constructive

/-- info: 'TDLean.Experiments.ConstructiveCount.demo_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveCount.demo_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.pointCountC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.pointCountC

/-- info: 'TDLean.Millennium.ConstructiveCount.apC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apC

/-- info: 'TDLean.Millennium.ConstructiveCount.apk1C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apk1C

/-- info: 'TDLean.Millennium.ConstructiveCount.apkPairC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkPairC

/-- info: 'TDLean.Millennium.ConstructiveCount.apkC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkC

/-- info: 'TDLean.Millennium.ConstructiveCount.apkC_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkC_zero

/-- info: 'TDLean.Millennium.ConstructiveCount.apkC_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkC_one

/-- info: 'TDLean.Millennium.ConstructiveCount.apkC_add_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkC_add_two

/-- info: 'TDLean.Millennium.ConstructiveCount.shortCountC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.shortCountC

/-- info: 'TDLean.Millennium.ConstructiveCount.cntZC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.cntZC

/-- info: 'TDLean.Millennium.ConstructiveCount.intCast_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.intCast_eq_zero_iff

/-- info: 'TDLean.Millennium.ConstructiveCount.eqnModP_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.eqnModP_iff

/-- info: 'TDLean.Millennium.ConstructiveCount.sumN_eq_sumRange' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.sumN_eq_sumRange

/-- info: 'TDLean.Millennium.ConstructiveCount.ind_eq_ite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ind_eq_ite

/-- info: 'TDLean.Millennium.ConstructiveCount.cntW_eq_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.cntW_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.apZ_eq_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apZ_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.goodZ_ite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.goodZ_ite

/-- info: 'TDLean.Millennium.ConstructiveCount.apkZ_eq_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkZ_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_2_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_2_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_3_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_3_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_5_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_5_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_7_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_7_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_11_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_11_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_sq_le_cf_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_sq_le_cf_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.apk_inv_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apk_inv_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W17'_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W17'_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W41'_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W41'_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W800'_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W800'_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.countY_eq_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.countY_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.countXY_eq_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.countXY_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.onCurve_iff_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.onCurve_iff_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ptN_eq_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ptN_eq_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.small_two_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.small_two_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.small_three_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.small_three_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.sum_zmod_eq_range_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.sum_zmod_eq_range_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.intZeroCore' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.intZeroCore

/-- info: 'TDLean.Millennium.ConstructiveCount.tcS_eq_sumRange' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.tcS_eq_sumRange

/-- info: 'TDLean.Millennium.ConstructiveCount.thetaCoeff_eq_finset_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.thetaCoeff_eq_finset_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.pointCount_eq_pointCountC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.pointCount_eq_pointCountC

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_eq_apC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_eq_apC

/-- info: 'TDLean.Millennium.ConstructiveCount.apk_eq_apkC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apk_eq_apkC

/-- info: 'TDLean.Millennium.ConstructiveCount.shortCount_eq_shortCountC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.shortCount_eq_shortCountC

/-- info: 'TDLean.Millennium.ConstructiveCount.cntZ_eq_cntZC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.cntZ_eq_cntZC

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_2_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_2_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_3_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_3_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_5_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_5_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_7_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_7_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap11_11_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap11_11_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.cntW_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.cntW_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.apZ_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apZ_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.apkZ_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apkZ_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_sq_le_cf_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_sq_le_cf_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.apk_inv_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.apk_inv_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W17'_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W17'_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W41'_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W41'_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ap_W800'_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ap_W800'_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.countY_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.countY_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.countXY_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.countXY_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.ptN_eq_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.ptN_eq_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.small_two_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.small_two_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.small_three_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.small_three_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.sum_zmod_eq_range_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.sum_zmod_eq_range_of_constructive

/-- info: 'TDLean.Millennium.ConstructiveCount.thetaCoeff_eq_finset_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveCount.thetaCoeff_eq_finset_of_constructive

/-- info: 'TDLean.Packages.ConstructiveCount.quorum_honest_overlap_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveCount.quorum_honest_overlap_constructive

/-- info: 'TDLean.Packages.ConstructiveCount.quorum_honest_overlap_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveCount.quorum_honest_overlap_of_constructive

/-- info: 'TDLean.Spectral.ConstructiveCount.selfpow_eq_self_iff_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveCount.selfpow_eq_self_iff_cast

/-- info: 'TDLean.Spectral.ConstructiveCount.nfix_eq_card_zmod_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveCount.nfix_eq_card_zmod_constructive

/-- info: 'TDLean.Spectral.ConstructiveCount.nfix_eq_card_zmod_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveCount.nfix_eq_card_zmod_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.prism_fiber_card_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.prism_fiber_card_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.fwdCountC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fwdCountC

/-- info: 'TDLean.Symbols.ConstructiveCount.infCountC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.infCountC

/-- info: 'TDLean.Symbols.ConstructiveCount.fiber_counts_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fiber_counts_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.half_ray_counts_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.half_ray_counts_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.half_ray_cone_equation_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.half_ray_cone_equation_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.set4_is_square_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.set4_is_square_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.fano_square_counts_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fano_square_counts_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.fourth_face_is_degenerate_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fourth_face_is_degenerate_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.base_dist_fibres_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.base_dist_fibres_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.pyramid_tables_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.pyramid_tables_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.sum_image_involution_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.sum_image_involution_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.energy_balanced_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.energy_balanced_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.reconstructC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.reconstructC

/-- info: 'TDLean.Symbols.ConstructiveCount.reconstructC_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.reconstructC_spec

/-- info: 'TDLean.Symbols.ConstructiveCount.gcd_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.gcd_eq'

/-- info: 'TDLean.Symbols.ConstructiveCount.coprime_iff'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.coprime_iff'

/-- info: 'TDLean.Symbols.ConstructiveCount.crt_correctness_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.crt_correctness_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.composeLearnersC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.composeLearnersC

/-- info: 'TDLean.Symbols.ConstructiveCount.COMPOSITION_IS_CRT_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.COMPOSITION_IS_CRT_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.composition_conjuncts_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.composition_conjuncts_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.axis_projection_invertible_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.axis_projection_invertible_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.prism_fiber_card_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.prism_fiber_card_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.fwdCount_eq_fwdCountC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fwdCount_eq_fwdCountC

/-- info: 'TDLean.Symbols.ConstructiveCount.infCount_eq_infCountC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.infCount_eq_infCountC

/-- info: 'TDLean.Symbols.ConstructiveCount.fiber_counts_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fiber_counts_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.half_ray_counts_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.half_ray_counts_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.half_ray_cone_equation_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.half_ray_cone_equation_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.card_cell11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.card_cell11

/-- info: 'TDLean.Symbols.ConstructiveCount.card_fano7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.card_fano7

/-- info: 'TDLean.Symbols.ConstructiveCount.fano_square_counts_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fano_square_counts_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.fourth_face_is_degenerate_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.fourth_face_is_degenerate_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.set4_is_square_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.set4_is_square_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.base_dist_fibres_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.base_dist_fibres_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.pyramid_tables_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.pyramid_tables_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.sum_image_involution_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.sum_image_involution_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.energy_balanced_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.energy_balanced_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.reconstruct_eq_reconstructC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.reconstruct_eq_reconstructC

/-- info: 'TDLean.Symbols.ConstructiveCount.composeLearners_eq_composeLearnersC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.composeLearners_eq_composeLearnersC

/-- info: 'TDLean.Symbols.ConstructiveCount.crt_correctness_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.crt_correctness_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.axis_projection_invertible_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.axis_projection_invertible_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.COMPOSITION_IS_CRT_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.COMPOSITION_IS_CRT_of_constructive

/-- info: 'TDLean.Symbols.ConstructiveCount.composition_conjuncts_of_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveCount.composition_conjuncts_of_constructive
