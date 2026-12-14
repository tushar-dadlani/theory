/-
  TDLean.Audit.ConstructiveReword -- axiom guards for step 2 of `docs/constructive/README.md`
  ("C rewordings"): the constructive counterparts of the TDLean results whose *statement* is
  classical, in the `…/ConstructiveReword.lean` modules (row by row in
  `docs/constructive/step2_C.tsv`).

  Every counterpart (and every `…_implies_…` lemma showing a principle is necessary) is within
  `[propext, Quot.sound]`. The bridge lemmas back to the original statements (`…_of_…`,
  `…_eq_…`, `Core.ConstructiveRewordEnum.*`) go through mathlib's `Finset`/`Fintype`/`|·|` or
  the classical instances, so they record `Classical.choice`, as the originals do.
-/

import TDLean.Core.ConstructiveRewordEnum
import TDLean.AIML.ConstructiveReword
import TDLean.ARC.ConstructiveReword
import TDLean.Category.ConstructiveReword
import TDLean.Complexity.ConstructiveReword
import TDLean.Experiments.ConstructiveReword
import TDLean.Foundations.ConstructiveReword
import TDLean.Millennium.ConstructiveReword
import TDLean.NumberTheory.ConstructiveReword
import TDLean.Packages.ConstructiveReword
import TDLean.Spectral.ConstructiveReword
import TDLean.Symbols.ConstructiveReword
import TDLean.Synthesis.ConstructiveReword

/-! ### Step 2 (C rewordings)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.ConstructiveRewordEnum.filter_card_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ConstructiveRewordEnum.filter_card_of_list

/-- info: 'TDLean.Core.ConstructiveRewordEnum.card_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ConstructiveRewordEnum.card_of_list

/-- info: 'TDLean.Core.ConstructiveRewordEnum.sum_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ConstructiveRewordEnum.sum_of_list

/-- info: 'TDLean.AIML.ConstructiveReword.oracleDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.oracleDec

/-- info: 'TDLean.AIML.ConstructiveReword.oracleDec_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.oracleDec_dec

/-- info: 'TDLean.AIML.ConstructiveReword.godel_ceiling_inconsistent_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godel_ceiling_inconsistent_dec

/-- info: 'TDLean.AIML.ConstructiveReword.lemma1_godel_ceiling_false_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.lemma1_godel_ceiling_false_dec

/-- info: 'TDLean.AIML.ConstructiveReword.self_reference_collapse_iff_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.self_reference_collapse_iff_nn

/-- info: 'TDLean.AIML.ConstructiveReword.not_forall_of_exists_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.not_forall_of_exists_not

/-- info: 'TDLean.AIML.ConstructiveReword.lemma2_trust_wall_false_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.lemma2_trust_wall_false_dec

/-- info: 'TDLean.AIML.ConstructiveReword.lemma2_trust_wall_false_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.lemma2_trust_wall_false_implies_em

/-- info: 'TDLean.AIML.ConstructiveReword.oracleDec_polyBounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.oracleDec_polyBounded

/-- info: 'TDLean.AIML.ConstructiveReword.in_P_all_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.in_P_all_dec

/-- info: 'TDLean.AIML.ConstructiveReword.inP_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.inP_implies_em

/-- info: 'TDLean.AIML.ConstructiveReword.inP_iff_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.inP_iff_em

/-- info: 'TDLean.AIML.ConstructiveReword.in_P_all_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.in_P_all_nn

/-- info: 'TDLean.AIML.ConstructiveReword.P_equals_NP_holds_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.P_equals_NP_holds_dec

/-- info: 'TDLean.AIML.ConstructiveReword.inNP_plift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.inNP_plift

/-- info: 'TDLean.AIML.ConstructiveReword.P_equals_NP_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.P_equals_NP_implies_em

/-- info: 'TDLean.AIML.ConstructiveReword.collapse_side' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.collapse_side

/-- info: 'TDLean.AIML.ConstructiveReword.p_eq_np_is_collapse_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.p_eq_np_is_collapse_dec

/-- info: 'TDLean.AIML.ConstructiveReword.p_eq_np_is_collapse_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.p_eq_np_is_collapse_implies_em

/-- info: 'TDLean.AIML.ConstructiveReword.not_P_ne_NP_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.not_P_ne_NP_dec

/-- info: 'TDLean.AIML.ConstructiveReword.trusted_computing_ceiling_iff_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.trusted_computing_ceiling_iff_dec

/-- info: 'TDLean.AIML.ConstructiveReword.godelDecide' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godelDecide

/-- info: 'TDLean.AIML.ConstructiveReword.godel_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godel_em

/-- info: 'TDLean.AIML.ConstructiveReword.godelSystem_of_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godelSystem_of_dec

/-- info: 'TDLean.AIML.ConstructiveReword.godelSystem_nonempty_of_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godelSystem_nonempty_of_dec

/-- info: 'TDLean.AIML.ConstructiveReword.godelSystem_nonempty_implies_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ConstructiveReword.godelSystem_nonempty_implies_em

/-- info: 'TDLean.ARC.ConstructiveReword.taskEqbD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.taskEqbD

/-- info: 'TDLean.ARC.ConstructiveReword.taskEqbD_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.taskEqbD_iff

/-- info: 'TDLean.ARC.ConstructiveReword.taskEqbD_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.taskEqbD_refl

/-- info: 'TDLean.ARC.ConstructiveReword.removeTaskD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.removeTaskD

/-- info: 'TDLean.ARC.ConstructiveReword.removeTaskD_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.removeTaskD_length

/-- info: 'TDLean.ARC.ConstructiveReword.mem_removeTaskD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.mem_removeTaskD

/-- info: 'TDLean.ARC.ConstructiveReword.applyTransitionD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.applyTransitionD

/-- info: 'TDLean.ARC.ConstructiveReword.applyTransitionD_remaining' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.applyTransitionD_remaining

/-- info: 'TDLean.ARC.ConstructiveReword.transition_decreases_remainingD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.transition_decreases_remainingD

/-- info: 'TDLean.ARC.ConstructiveReword.index_changes_by_oneD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.index_changes_by_oneD

/-- info: 'TDLean.ARC.ConstructiveReword.partition_preservedD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.partition_preservedD

/-- info: 'TDLean.ARC.ConstructiveReword.processTasksD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.processTasksD

/-- info: 'TDLean.ARC.ConstructiveReword.mem_processTasksD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.mem_processTasksD

/-- info: 'TDLean.ARC.ConstructiveReword.process_terminatesD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.process_terminatesD

/-- info: 'TDLean.ARC.ConstructiveReword.process_own_remainingD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.process_own_remainingD

/-- info: 'TDLean.ARC.ConstructiveReword.processTasks_subD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.processTasks_subD

/-- info: 'TDLean.ARC.ConstructiveReword.invComm_alwaysD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.invComm_alwaysD

/-- info: 'TDLean.ARC.ConstructiveReword.taskEqb_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.taskEqb_eq_D

/-- info: 'TDLean.ARC.ConstructiveReword.removeTask_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.removeTask_eq_D

/-- info: 'TDLean.ARC.ConstructiveReword.applyTransition_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.applyTransition_eq_D

/-- info: 'TDLean.ARC.ConstructiveReword.processTasks_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.processTasks_eq_D

/-- info: 'TDLean.ARC.ConstructiveReword.process_terminates_of_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.process_terminates_of_D

/-- info: 'TDLean.ARC.ConstructiveReword.index_changes_by_one_of_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.index_changes_by_one_of_D

/-- info: 'TDLean.ARC.ConstructiveReword.WLPO' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.WLPO

/-- info: 'TDLean.ARC.ConstructiveReword.taskEqb_implies_wlpo' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.taskEqb_implies_wlpo

/-- info: 'TDLean.ARC.ConstructiveReword.classifyOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.classifyOf

/-- info: 'TDLean.ARC.ConstructiveReword.classifier_of_finder' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.classifier_of_finder

/-- info: 'TDLean.ARC.ConstructiveReword.nonterminal_count_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.nonterminal_count_list

/-- info: 'TDLean.ARC.ConstructiveReword.nonterminal_count_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.nonterminal_count_of_list

/-- info: 'TDLean.ARC.ConstructiveReword.axis_counts_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.axis_counts_lists

/-- info: 'TDLean.ARC.ConstructiveReword.axis_counts_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ConstructiveReword.axis_counts_of_lists

/-- info: 'TDLean.Category.ConstructiveReword.chi_algebra_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.chi_algebra_dec

/-- info: 'TDLean.Category.ConstructiveReword.chi_algebra_implies_wem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.chi_algebra_implies_wem

/-- info: 'TDLean.Category.ConstructiveReword.lawvere_diag_facts_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.lawvere_diag_facts_dec

/-- info: 'TDLean.Category.ConstructiveReword.lawvere_diag_facts_implies_dne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.lawvere_diag_facts_implies_dne

/-- info: 'TDLean.Category.ConstructiveReword.goal_facts_weak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.goal_facts_weak

/-- info: 'TDLean.Category.ConstructiveReword.exists_not_of_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.exists_not_of_list

/-- info: 'TDLean.Category.ConstructiveReword.goal_facts_dec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.goal_facts_dec

/-- info: 'TDLean.Category.ConstructiveReword.goal_facts_implies_wem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.goal_facts_implies_wem

/-- info: 'TDLean.Category.ConstructiveReword.TOPOS_PROVER_MASTER_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.TOPOS_PROVER_MASTER_dec

/-- info: 'TDLean.Category.ConstructiveReword.negation_has_gap_constructive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.ConstructiveReword.negation_has_gap_constructive

/-- info: 'TDLean.Complexity.ConstructiveReword.verified_iff_no_obstruction_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.verified_iff_no_obstruction_dec

/-- info: 'TDLean.Complexity.ConstructiveReword.verified_iff_no_obstruction_implies_dne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.verified_iff_no_obstruction_implies_dne

/-- info: 'TDLean.Complexity.ConstructiveReword.stratumDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.stratumDec

/-- info: 'TDLean.Complexity.ConstructiveReword.S3NonemptyDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.S3NonemptyDec

/-- info: 'TDLean.Complexity.ConstructiveReword.stratification_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.stratification_dec

/-- info: 'TDLean.Complexity.ConstructiveReword.stratum_eq_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.stratum_eq_dec

/-- info: 'TDLean.Complexity.ConstructiveReword.stratification_of_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.ConstructiveReword.stratification_of_dec

/-- info: 'TDLean.Experiments.ConstructiveReword.kd_facts_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveReword.kd_facts_list

/-- info: 'TDLean.Experiments.ConstructiveReword.kd_facts_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.ConstructiveReword.kd_facts_of_list

/-- info: 'TDLean.Foundations.ConstructiveReword.the_contradiction_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveReword.the_contradiction_nn

/-- info: 'TDLean.Foundations.ConstructiveReword.the_contradiction_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveReword.the_contradiction_dec

/-- info: 'TDLean.Foundations.ConstructiveReword.the_contradiction_implies_dne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.ConstructiveReword.the_contradiction_implies_dne

/-- info: 'TDLean.Millennium.ConstructiveReword.P_ne_NP_iff_weak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveReword.P_ne_NP_iff_weak

/-- info: 'TDLean.Millennium.ConstructiveReword.P_ne_NP_iff_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ConstructiveReword.P_ne_NP_iff_nn

/-- info: 'TDLean.NumberTheory.ConstructiveReword.q_union_complement_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveReword.q_union_complement_dec

/-- info: 'TDLean.NumberTheory.ConstructiveReword.q_union_complement_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveReword.q_union_complement_implies_em

/-- info: 'TDLean.NumberTheory.ConstructiveReword.nat_pred_algebra_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveReword.nat_pred_algebra_dec

/-- info: 'TDLean.NumberTheory.ConstructiveReword.nat_pred_algebra_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ConstructiveReword.nat_pred_algebra_implies_em

/-- info: 'TDLean.Packages.ConstructiveReword.stratumDecide' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.stratumDecide

/-- info: 'TDLean.Packages.ConstructiveReword.stratum_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.stratum_em

/-- info: 'TDLean.Packages.ConstructiveReword.stratum_basics_constructive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.stratum_basics_constructive

/-- info: 'TDLean.Packages.ConstructiveReword.completeSystemDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.completeSystemDec

/-- info: 'TDLean.Packages.ConstructiveReword.complete_system_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.complete_system_dec

/-- info: 'TDLean.Packages.ConstructiveReword.completeSystemOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.completeSystemOf

/-- info: 'TDLean.Packages.ConstructiveReword.complete_system_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.complete_system_of

/-- info: 'TDLean.Packages.ConstructiveReword.completeSystem_eq_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.completeSystem_eq_dec

/-- info: 'TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_dec

/-- info: 'TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_nn

/-- info: 'TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_implies_dne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.signature_axioms_degenerate_implies_dne

/-- info: 'TDLean.Packages.ConstructiveReword.find_common_dec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.find_common_dec

/-- info: 'TDLean.Packages.ConstructiveReword.find_common_implies_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.find_common_implies_em

/-- info: 'TDLean.Packages.ConstructiveReword.qc_conflict_implies_equivocation_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.qc_conflict_implies_equivocation_dec

/-- info: 'TDLean.Packages.ConstructiveReword.qc_conflict_implies_equivocation_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.qc_conflict_implies_equivocation_nn

/-- info: 'TDLean.Packages.ConstructiveReword.fibre_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.fibre_lists

/-- info: 'TDLean.Packages.ConstructiveReword.fibre_cards_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.ConstructiveReword.fibre_cards_of_lists

/-- info: 'TDLean.Spectral.ConstructiveReword.ompow_eq_epow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.ompow_eq_epow

/-- info: 'TDLean.Spectral.ConstructiveReword.toQA_ompow_of_epow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.toQA_ompow_of_epow

/-- info: 'TDLean.Spectral.ConstructiveReword.LPO' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.LPO

/-- info: 'TDLean.Spectral.ConstructiveReword.has_mass_gap_min_of_lpo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.has_mass_gap_min_of_lpo

/-- info: 'TDLean.Spectral.ConstructiveReword.has_mass_gap_min_implies_lpo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.has_mass_gap_min_implies_lpo

/-- info: 'TDLean.Spectral.ConstructiveReword.bounded_has_max_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.bounded_has_max_dec

/-- info: 'TDLean.Spectral.ConstructiveReword.bounded_has_max_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveReword.bounded_has_max_implies_em

/-- info: 'TDLean.Symbols.ConstructiveReword.vanishingUnit_one_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.vanishingUnit_one_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.LPO' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.LPO

/-- info: 'TDLean.Symbols.ConstructiveReword.halts_em_implies_lpo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.halts_em_implies_lpo

/-- info: 'TDLean.Symbols.ConstructiveReword.kernel_iff_implies_dne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.kernel_iff_implies_dne

/-- info: 'TDLean.Symbols.ConstructiveReword.nothingProvedOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.nothingProvedOf

/-- info: 'TDLean.Symbols.ConstructiveReword.still_incomplete_false_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.still_incomplete_false_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.still_incomplete_false_implies_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.still_incomplete_false_implies_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.still_incomplete_false_implies_nn_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.still_incomplete_false_implies_nn_em

/-- info: 'TDLean.Symbols.ConstructiveReword.embedding_respects_depth_false_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.embedding_respects_depth_false_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.embedding_respects_depth_false_implies_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.embedding_respects_depth_false_implies_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.substrate_capacity_empty_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.substrate_capacity_empty_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.substrate_capacity_empty_implies_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.substrate_capacity_empty_implies_nn

/-- info: 'TDLean.Symbols.ConstructiveReword.sym9_tables_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.sym9_tables_list

/-- info: 'TDLean.Symbols.ConstructiveReword.sym9_energy_sum_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.sym9_energy_sum_of_list

/-- info: 'TDLean.Symbols.ConstructiveReword.axis_equiv_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.axis_equiv_lists

/-- info: 'TDLean.Symbols.ConstructiveReword.axis_card_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.ConstructiveReword.axis_card_of_lists

/-- info: 'TDLean.Synthesis.ConstructiveReword.level7_table_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.level7_table_list

/-- info: 'TDLean.Synthesis.ConstructiveReword.level7_card_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.level7_card_of_list

/-- info: 'TDLean.Synthesis.ConstructiveReword.lotus_CIC_structural_equivalence_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.lotus_CIC_structural_equivalence_nn

/-- info: 'TDLean.Synthesis.ConstructiveReword.lotus_implies_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.lotus_implies_em

/-- info: 'TDLean.Synthesis.ConstructiveReword.search_narrows_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.search_narrows_dec

/-- info: 'TDLean.Synthesis.ConstructiveReword.search_narrows_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.search_narrows_implies_em

/-- info: 'TDLean.Synthesis.ConstructiveReword.observer_exists_unique_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.observer_exists_unique_dec

/-- info: 'TDLean.Synthesis.ConstructiveReword.observer_exists_unique_implies_em' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.ConstructiveReword.observer_exists_unique_implies_em
