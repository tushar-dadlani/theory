/-
  TDLean.Audit.GeometryCover1 -- axiom guards for TDLean.Geometry.CoqCover1
  (unnamed geometry-metric results, phase 2). Tier L1 or below
  (propext, Classical.choice, Quot.sound).
-/
import TDLean.Geometry.CoqCover1

/-- info: 'TDLean.Geometry.CoqCover1.block_inline_partition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.block_inline_partition

/-- info: 'TDLean.Geometry.CoqCover1.document_is_block' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.document_is_block

/-- info: 'TDLean.Geometry.CoqCover1.unknown_not_block' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.unknown_not_block

/-- info: 'TDLean.Geometry.CoqCover1.fallback_nonempty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.fallback_nonempty

/-- info: 'TDLean.Geometry.CoqCover1.identical_nodes_same_hash' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.identical_nodes_same_hash

/-- info: 'TDLean.Geometry.CoqCover1.different_content_different_hash' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.different_content_different_hash

/-- info: 'TDLean.Geometry.CoqCover1.different_content_different_hash_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.different_content_different_hash_independent

/-- info: 'TDLean.Geometry.CoqCover1.child_change_changes_parent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.child_change_changes_parent

/-- info: 'TDLean.Geometry.CoqCover1.doc_hash_is_root_hash' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.doc_hash_is_root_hash

/-- info: 'TDLean.Geometry.CoqCover1.chain_extends_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.chain_extends_refl

/-- info: 'TDLean.Geometry.CoqCover1.chain_extends_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.chain_extends_trans

/-- info: 'TDLean.Geometry.CoqCover1.step_persists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.step_persists

/-- info: 'TDLean.Geometry.CoqCover1.append_step_longer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.append_step_longer

/-- info: 'TDLean.Geometry.CoqCover1.empty_chain_nonincreasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.empty_chain_nonincreasing

/-- info: 'TDLean.Geometry.CoqCover1.singleton_nonincreasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.singleton_nonincreasing

/-- info: 'TDLean.Geometry.CoqCover1.append_nonincreases_fidelity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.append_nonincreases_fidelity

/-- info: 'TDLean.Geometry.CoqCover1.empty_diff_clean' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.empty_diff_clean

/-- info: 'TDLean.Geometry.CoqCover1.clean_no_nodes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.clean_no_nodes

/-- info: 'TDLean.Geometry.CoqCover1.union_merge_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.union_merge_complete

/-- info: 'TDLean.Geometry.CoqCover1.merge_idempotent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.merge_idempotent

/-- info: 'TDLean.Geometry.CoqCover1.ancestor_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.ancestor_preserved

/-- info: 'TDLean.Geometry.CoqCover1.modified_records_prev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.modified_records_prev

/-- info: 'TDLean.Geometry.CoqCover1.fallback_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.fallback_total

/-- info: 'TDLean.Geometry.CoqCover1.unknown_fallback_span' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.unknown_fallback_span

/-- info: 'TDLean.Geometry.CoqCover1.document_fallback_main' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.document_fallback_main

/-- info: 'TDLean.Geometry.CoqCover1.all_nodes_html_compatible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.all_nodes_html_compatible

/-- info: 'TDLean.Geometry.CoqCover1.known_sublist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.known_sublist

/-- info: 'TDLean.Geometry.CoqCover1.no_unknown_after_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.no_unknown_after_filter

/-- info: 'TDLean.Geometry.CoqCover1.min_wire_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.min_wire_length

/-- info: 'TDLean.Geometry.CoqCover1.roundtrip_is_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.roundtrip_is_identity

/-- info: 'TDLean.Geometry.CoqCover1.encode_min_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.encode_min_length

/-- info: 'TDLean.Geometry.CoqCover1.fidelity_upper_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.fidelity_upper_bound

/-- info: 'TDLean.Geometry.CoqCover1.fidelity_lower_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.fidelity_lower_bound

/-- info: 'TDLean.Geometry.CoqCover1.foldl_min_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.foldl_min_le

/-- info: 'TDLean.Geometry.CoqCover1.min_fidelity_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.min_fidelity_bounded

/-- info: 'TDLean.Geometry.CoqCover1.ownership_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.ownership_bounded

/-- info: 'TDLean.Geometry.CoqCover1.signed_higher_ownership' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.signed_higher_ownership

/-- info: 'TDLean.Geometry.CoqCover1.no_trackers_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.no_trackers_unchanged

/-- info: 'TDLean.Geometry.CoqCover1.more_trackers_lower_ownership' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.more_trackers_lower_ownership

/-- info: 'TDLean.Geometry.CoqCover1.conversion_monotone_fidelity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.conversion_monotone_fidelity

/-- info: 'TDLean.Geometry.CoqCover1.SDF_INVARIANTS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.SDF_INVARIANTS

/-- info: 'TDLean.Geometry.CoqCover1.signing_improves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.signing_improves_score

/-- info: 'TDLean.Geometry.CoqCover1.chain_nonneg_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.chain_nonneg_length

/-- info: 'TDLean.Geometry.CoqCover1.append_strict_grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.append_strict_grow

/-- info: 'TDLean.Geometry.CoqCover1.step_permanent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.step_permanent

/-- info: 'TDLean.Geometry.CoqCover1.unknown_always_renderable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.unknown_always_renderable

/-- info: 'TDLean.Geometry.CoqCover1.zero_fidelity_score' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.zero_fidelity_score

/-- info: 'TDLean.Geometry.CoqCover1.max_fidelity_contribution' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover1.max_fidelity_contribution
