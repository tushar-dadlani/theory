/-
  TDLean.Audit.AIMLWave1 -- axiom guards for: AI/ML -- wave 1 (`ai-ml/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.AIML.Agents
import TDLean.AIML.AgentsProofLimits
import TDLean.AIML.Codec
import TDLean.AIML.ComputerBalanced
import TDLean.AIML.ComputerCodeGen
import TDLean.AIML.ComputerIso
import TDLean.AIML.Language
import TDLean.AIML.Learning
import TDLean.AIML.LearningDiamond
import TDLean.AIML.Memory
import TDLean.AIML.SAT3
import TDLean.AIML.SAT3English
import TDLean.AIML.SAT3Operations
import TDLean.AIML.Transformer
import TDLean.AIML.TransformerTemporal

/-! ### AI/ML -- wave 1 (`ai-ml/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.AIML.Transformer.uniform_no_unique_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.uniform_no_unique_min

/-- info: 'TDLean.AIML.Transformer.unique_min_not_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.unique_min_not_uniform

/-- info: 'TDLean.AIML.Transformer.wall_iff_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.wall_iff_false

/-- info: 'TDLean.AIML.Transformer.graph_unique_min_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.graph_unique_min_degree

/-- info: 'TDLean.AIML.Transformer.softmax_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.softmax_pos

/-- info: 'TDLean.AIML.Transformer.softmax_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.softmax_sum_one

/-- info: 'TDLean.AIML.Transformer.attention_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.attention_le

/-- info: 'TDLean.AIML.Transformer.attention_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.attention_ge

/-- info: 'TDLean.AIML.TransformerTemporal.arithmetic_residue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.arithmetic_residue

/-- info: 'TDLean.AIML.TransformerTemporal.proposition_temporal_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.proposition_temporal_inversion

/-- info: 'TDLean.AIML.TransformerTemporal.identity_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.identity_preservation

/-- info: 'TDLean.AIML.TransformerTemporal.coq_identity_claim_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.coq_identity_claim_false

/-- info: 'TDLean.AIML.TransformerTemporal.llm_admits_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.llm_admits_inconsistent

/-- info: 'TDLean.AIML.TransformerTemporal.coq_embedding_not_provable_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.coq_embedding_not_provable_refuted

/-- info: 'TDLean.AIML.TransformerTemporal.attractors_grounding_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.attractors_grounding_vacuous

/-- info: 'TDLean.AIML.TransformerTemporal.lawvere_not_instantiated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.lawvere_not_instantiated

/-- info: 'TDLean.AIML.TransformerTemporal.coq_stereographic_degeneracy_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.coq_stereographic_degeneracy_refuted

/-- info: 'TDLean.AIML.TransformerTemporal.coq_global_invalidity_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.coq_global_invalidity_refuted

/-- info: 'TDLean.AIML.TransformerTemporal.coq_path_destruction_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.coq_path_destruction_refuted

/-- info: 'TDLean.AIML.TransformerTemporal.phantom_chaining_grounding_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.phantom_chaining_grounding_vacuous

/-- info: 'TDLean.AIML.TransformerTemporal.ieee754_breaks_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.TransformerTemporal.ieee754_breaks_composition

/-- info: 'TDLean.AIML.Codec.halfstep_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.halfstep_lossless

/-- info: 'TDLean.AIML.Codec.disc_is_gap_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.disc_is_gap_sq

/-- info: 'TDLean.AIML.Codec.traversal_p_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.traversal_p_exact

/-- info: 'TDLean.AIML.Codec.coq_h_encodes_sum_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.coq_h_encodes_sum_false

/-- info: 'TDLean.AIML.Codec.decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.decode_roundtrip

/-- info: 'TDLean.AIML.Codec.encode_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.encode_mod2

/-- info: 'TDLean.AIML.Codec.encode_div2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.encode_div2

/-- info: 'TDLean.AIML.Codec.T_involution_and_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.T_involution_and_fixed

/-- info: 'TDLean.AIML.Codec.T_surjective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.T_surjective

/-- info: 'TDLean.AIML.Codec.master_encoding_pipeline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.master_encoding_pipeline

/-- info: 'TDLean.AIML.Codec.learned_same_is_halfstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.learned_same_is_halfstep

/-- info: 'TDLean.AIML.Codec.learned_diff_is_integer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.learned_diff_is_integer

/-- info: 'TDLean.AIML.Codec.context_determines_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.context_determines_position

/-- info: 'TDLean.AIML.Codec.relabel_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.relabel_invariant

/-- info: 'TDLean.AIML.Codec.coq_learned_consistent_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Codec.coq_learned_consistent_false

/-- info: 'TDLean.AIML.Language.kernels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.kernels

/-- info: 'TDLean.AIML.Language.kernel_size_order' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.kernel_size_order

/-- info: 'TDLean.AIML.Language.rust_plus_empty_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.rust_plus_empty_kernel

/-- info: 'TDLean.AIML.Language.trust_min_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.trust_min_meet

/-- info: 'TDLean.AIML.Language.zone_preservation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.zone_preservation

/-- info: 'TDLean.AIML.Language.consume_invalidates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.consume_invalidates

/-- info: 'TDLean.AIML.Language.classify_exhaustive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.classify_exhaustive

/-- info: 'TDLean.AIML.Language.io_outward_requires_located' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.io_outward_requires_located

/-- info: 'TDLean.AIML.Language.type_zone_partition_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Language.type_zone_partition_false

/-- info: 'TDLean.AIML.SAT3.satisfiable_iff_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.satisfiable_iff_fin

/-- info: 'TDLean.AIML.SAT3.instDecidableSatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.instDecidableSatisfiable

/-- info: 'TDLean.AIML.SAT3.no_bounded_prefix_decides' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.no_bounded_prefix_decides

/-- info: 'TDLean.AIML.SAT3.d_bounded_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.d_bounded_false

/-- info: 'TDLean.AIML.SAT3.locate_deterministic_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.locate_deterministic_false

/-- info: 'TDLean.AIML.SAT3.trivial_axioms_hold' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.trivial_axioms_hold

/-- info: 'TDLean.AIML.SAT3.feedback_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.feedback_monotone

/-- info: 'TDLean.AIML.SAT3.feedback_converges_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.feedback_converges_false

/-- info: 'TDLean.AIML.SAT3.feedback_converges_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.feedback_converges_succ

/-- info: 'TDLean.AIML.SAT3.d_zero_permanent_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.d_zero_permanent_false

/-- info: 'TDLean.AIML.SAT3.d_zero_permanent_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.d_zero_permanent_step

/-- info: 'TDLean.AIML.SAT3Operations.locate_is_minimum_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.locate_is_minimum_inconsistent

/-- info: 'TDLean.AIML.SAT3Operations.hasEmptyClause_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.hasEmptyClause_never

/-- info: 'TDLean.AIML.SAT3Operations.detect_cause_zone_linear_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.detect_cause_zone_linear_false

/-- info: 'TDLean.AIML.SAT3Operations.merkle_root_injective_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.merkle_root_injective_false

/-- info: 'TDLean.AIML.SAT3Operations.boundary_exists_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.boundary_exists_false

/-- info: 'TDLean.AIML.SAT3Operations.at_boundary_of_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.at_boundary_of_mem

/-- info: 'TDLean.AIML.SAT3Operations.unsatisfiable_is_cause_zone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.unsatisfiable_is_cause_zone

/-- info: 'TDLean.AIML.SAT3Operations.add_clause_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.add_clause_monotone

/-- info: 'TDLean.AIML.SAT3Operations.add_clause_preserves_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.add_clause_preserves_invariant

/-- info: 'TDLean.AIML.SAT3Operations.remove_clause_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.remove_clause_monotone

/-- info: 'TDLean.AIML.SAT3Operations.add_remove_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.add_remove_identity

/-- info: 'TDLean.AIML.SAT3Operations.substitute_homomorphism' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.substitute_homomorphism

/-- info: 'TDLean.AIML.SAT3Operations.forced_literal_in_invariant_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.forced_literal_in_invariant_false

/-- info: 'TDLean.AIML.SAT3Operations.forced_literal_satisfiable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.forced_literal_satisfiable

/-- info: 'TDLean.AIML.SAT3Operations.resolution_sound_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.resolution_sound_false

/-- info: 'TDLean.AIML.SAT3Operations.resolution_reduces_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.resolution_reduces_false

/-- info: 'TDLean.AIML.SAT3Operations.resolution_sound_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.resolution_sound_general

/-- info: 'TDLean.AIML.SAT3Operations.satisfies_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.satisfies_append

/-- info: 'TDLean.AIML.SAT3Operations.intersect_comm_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.intersect_comm_assoc

/-- info: 'TDLean.AIML.SAT3Operations.union_satisfiable_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.union_satisfiable_false

/-- info: 'TDLean.AIML.SAT3Operations.union_satisfiable_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.union_satisfiable_left

/-- info: 'TDLean.AIML.SAT3Operations.cook_reduction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.cook_reduction

/-- info: 'TDLean.AIML.SAT3Operations.feedback_converges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.feedback_converges

/-- info: 'TDLean.AIML.SAT3Operations.store_english_satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.store_english_satisfiable

/-- info: 'TDLean.AIML.SAT3Operations.cause_zone_detection_correct_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3Operations.cause_zone_detection_correct_false

/-- info: 'TDLean.AIML.SAT3English.pos_neg_inconsistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.pos_neg_inconsistent

/-- info: 'TDLean.AIML.SAT3English.dimensions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.dimensions

/-- info: 'TDLean.AIML.SAT3English.entity_relation_overlap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.entity_relation_overlap

/-- info: 'TDLean.AIML.SAT3English.satisfies_true_of_allPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.satisfies_true_of_allPos

/-- info: 'TDLean.AIML.SAT3English.atomic_satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.atomic_satisfiable

/-- info: 'TDLean.AIML.SAT3English.modal_preserves_satisfiability' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.modal_preserves_satisfiability

/-- info: 'TDLean.AIML.SAT3English.anaphora_resolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.anaphora_resolved

/-- info: 'TDLean.AIML.SAT3English.passive_role_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.passive_role_swap

/-- info: 'TDLean.AIML.SAT3English.violation_produces_encoding' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.violation_produces_encoding

/-- info: 'TDLean.AIML.SAT3English.quantifier_consistency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.quantifier_consistency

/-- info: 'TDLean.AIML.SAT3English.conditional_satisfiable_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.conditional_satisfiable_false

/-- info: 'TDLean.AIML.SAT3English.wf_complex_satisfiable_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.wf_complex_satisfiable_false

/-- info: 'TDLean.AIML.SAT3English.negation_collision_unsat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.negation_collision_unsat

/-- info: 'TDLean.AIML.SAT3English.negation_satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.negation_satisfiable

/-- info: 'TDLean.AIML.SAT3English.add_sentence_satisfies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.add_sentence_satisfies

/-- info: 'TDLean.AIML.SAT3English.correction_well_formed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.correction_well_formed

/-- info: 'TDLean.AIML.SAT3English.extract_triples_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3English.extract_triples_nonempty

/-- info: 'TDLean.AIML.ComputerIso.gf2_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.gf2_laws

/-- info: 'TDLean.AIML.ComputerIso.isoSolve_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.isoSolve_none

/-- info: 'TDLean.AIML.ComputerIso.np_encode_inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.np_encode_inconsistent

/-- info: 'TDLean.AIML.ComputerIso.turing_complete_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.turing_complete_false

/-- info: 'TDLean.AIML.ComputerIso.rank_difference_decreases_inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.rank_difference_decreases_inconsistent

/-- info: 'TDLean.AIML.ComputerIso.bootstrap_spans_gl_inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.bootstrap_spans_gl_inconsistent

/-- info: 'TDLean.AIML.ComputerIso.total_complexity_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.total_complexity_value

/-- info: 'TDLean.AIML.ComputerIso.in_NP_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.in_NP_all

/-- info: 'TDLean.AIML.ComputerIso.P_equals_NP_vacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerIso.P_equals_NP_vacuous

/-- info: 'TDLean.AIML.ComputerBalanced.self_dual_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.self_dual_involution

/-- info: 'TDLean.AIML.ComputerBalanced.self_dual_in_01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.self_dual_in_01

/-- info: 'TDLean.AIML.ComputerBalanced.self_dual_unique_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.self_dual_unique_fixed_point

/-- info: 'TDLean.AIML.ComputerBalanced.boundary_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.boundary_dual

/-- info: 'TDLean.AIML.ComputerBalanced.resource_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.resource_duality

/-- info: 'TDLean.AIML.ComputerBalanced.total_cost_is_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerBalanced.total_cost_is_linear

/-- info: 'TDLean.AIML.ComputerCodeGen.godelSystem_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerCodeGen.godelSystem_nonempty

/-- info: 'TDLean.AIML.ComputerCodeGen.reduce_to_four_surjective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerCodeGen.reduce_to_four_surjective

/-- info: 'TDLean.AIML.ComputerCodeGen.reduction_not_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.ComputerCodeGen.reduction_not_injective

/-- info: 'TDLean.AIML.SAT3.SAT3PolyTimeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.SAT3.SAT3PolyTimeConjecture

/-- info: 'TDLean.AIML.Agents.tower_domain_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.tower_domain_iff

/-- info: 'TDLean.AIML.Agents.tower_kernel_succ_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.tower_kernel_succ_empty

/-- info: 'TDLean.AIML.Agents.tower_domain_in_span' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.tower_domain_in_span

/-- info: 'TDLean.AIML.Agents.advance_transforms_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.advance_transforms_iff

/-- info: 'TDLean.AIML.Agents.tower_preservation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.tower_preservation

/-- info: 'TDLean.AIML.Agents.advance_is_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.advance_is_sound

/-- info: 'TDLean.AIML.Agents.agent_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.agent_invariant

/-- info: 'TDLean.AIML.Agents.return_function_violated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.return_function_violated

/-- info: 'TDLean.AIML.Agents.buddhahood_unit_perturbation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Agents.buddhahood_unit_perturbation

/-- info: 'TDLean.AIML.AgentsProofLimits.godel_ceiling_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.godel_ceiling_inconsistent

/-- info: 'TDLean.AIML.AgentsProofLimits.lemma1_godel_ceiling_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.lemma1_godel_ceiling_false

/-- info: 'TDLean.AIML.AgentsProofLimits.self_reference_collapse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.self_reference_collapse_iff

/-- info: 'TDLean.AIML.AgentsProofLimits.rice_theorem_for_trust_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.rice_theorem_for_trust_iff

/-- info: 'TDLean.AIML.AgentsProofLimits.lemma2_trust_wall_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.lemma2_trust_wall_false

/-- info: 'TDLean.AIML.AgentsProofLimits.lemma2_trust_wall_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.lemma2_trust_wall_counterexample

/-- info: 'TDLean.AIML.AgentsProofLimits.in_P_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.in_P_all

/-- info: 'TDLean.AIML.AgentsProofLimits.P_equals_NP_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.P_equals_NP_holds

/-- info: 'TDLean.AIML.AgentsProofLimits.p_eq_np_is_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.p_eq_np_is_collapse

/-- info: 'TDLean.AIML.AgentsProofLimits.not_P_ne_NP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.not_P_ne_NP

/-- info: 'TDLean.AIML.AgentsProofLimits.trusted_computing_ceiling_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.AgentsProofLimits.trusted_computing_ceiling_iff

/-- info: 'TDLean.AIML.Memory.cosine_sim_well_defined_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.cosine_sim_well_defined_false

/-- info: 'TDLean.AIML.Memory.cosine_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.cosine_mem_Icc

/-- info: 'TDLean.AIML.Memory.dirac_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.dirac_nonneg

/-- info: 'TDLean.AIML.Memory.dirac_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.dirac_self

/-- info: 'TDLean.AIML.Memory.label_stable_forces_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.label_stable_forces_constant

/-- info: 'TDLean.AIML.Memory.generators_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.generators_bounded

/-- info: 'TDLean.AIML.Memory.memory_algebra_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.memory_algebra_closed

/-- info: 'TDLean.AIML.Memory.running_average_converges' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.running_average_converges

/-- info: 'TDLean.AIML.Memory.override_reconverges' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Memory.override_reconverges

/-- info: 'TDLean.AIML.Learning.gd_iter_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.gd_iter_sub

/-- info: 'TDLean.AIML.Learning.gd_loss_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.gd_loss_step

/-- info: 'TDLean.AIML.Learning.gd_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.gd_exact_iff

/-- info: 'TDLean.AIML.Learning.gd_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.gd_tendsto

/-- info: 'TDLean.AIML.Learning.grid_closed_under_update_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.grid_closed_under_update_false

/-- info: 'TDLean.AIML.Learning.grid_update_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.grid_update_fine

/-- info: 'TDLean.AIML.Learning.fill_does_not_increase_gaps_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.fill_does_not_increase_gaps_false

/-- info: 'TDLean.AIML.Learning.missing_fillAllGaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.missing_fillAllGaps

/-- info: 'TDLean.AIML.Learning.length_fillAllGaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.length_fillAllGaps

/-- info: 'TDLean.AIML.Learning.train_converges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.train_converges

/-- info: 'TDLean.AIML.Learning.train_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.train_monotone

/-- info: 'TDLean.AIML.Learning.fillGap_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.fillGap_between

/-- info: 'TDLean.AIML.Learning.gap_midpoint_never_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.gap_midpoint_never_unique

/-- info: 'TDLean.AIML.Learning.reflect_fixed_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.reflect_fixed_point

/-- info: 'TDLean.AIML.Learning.q_converged_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.q_converged_ne

/-- info: 'TDLean.AIML.Learning.eq_of_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.eq_of_inner_eq

/-- info: 'TDLean.AIML.Learning.observer_approaches_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Learning.observer_approaches_vanishing

/-- info: 'TDLean.AIML.LearningDiamond.toInt_field3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.toInt_field3

/-- info: 'TDLean.AIML.LearningDiamond.field3_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.field3_comm

/-- info: 'TDLean.AIML.LearningDiamond.field3_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.field3_assoc

/-- info: 'TDLean.AIML.LearningDiamond.isFixedPoint_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.isFixedPoint_iff

/-- info: 'TDLean.AIML.LearningDiamond.learnIter_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.learnIter_periodic

/-- info: 'TDLean.AIML.LearningDiamond.training_never_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.training_never_converges

/-- info: 'TDLean.AIML.LearningDiamond.diamond_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.diamond_table

/-- info: 'TDLean.AIML.LearningDiamond.field_period_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.field_period_6

/-- info: 'TDLean.AIML.LearningDiamond.field_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.field_balanced

/-- info: 'TDLean.AIML.LearningDiamond.crt_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.crt_six

/-- info: 'TDLean.AIML.LearningDiamond.fieldFold_eq_F_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.fieldFold_eq_F_iff

/-- info: 'TDLean.AIML.LearningDiamond.double_odd_is_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.LearningDiamond.double_odd_is_N

/-- info: 'TDLean.AIML.Transformer.softmaxRows_stochastic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.softmaxRows_stochastic

/-- info: 'TDLean.AIML.Transformer.attn_mem_hull' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.attn_mem_hull

/-- info: 'TDLean.AIML.Transformer.attn_perm_invariant' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.attn_perm_invariant

/-- info: 'TDLean.AIML.Transformer.attn_query_equivariant' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.Transformer.attn_query_equivariant
