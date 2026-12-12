/-
  TDLean.Audit.BiologyWave1 -- axiom guards for: Biology -- wave 1 (`biology/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Biology.Helix
import TDLean.Biology.HelixArith
import TDLean.Biology.Protein
import TDLean.Biology.Drug
import TDLean.Biology.GeneticCode
import TDLean.Biology.BioCategory
import TDLean.Biology.Spectral
import TDLean.Biology.Dirac

/-! ### Biology -- wave 1 (`biology/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Biology.Helix.nand_universal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.nand_universal

/-- info: 'TDLean.Biology.Helix.helix_gates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helix_gates

/-- info: 'TDLean.Biology.Helix.helixFullAdder_correct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helixFullAdder_correct

/-- info: 'TDLean.Biology.Helix.law3_C_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law3_C_identity

/-- info: 'TDLean.Biology.Helix.operator_recovery' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.operator_recovery

/-- info: 'TDLean.Biology.Helix.law2_eq_nor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law2_eq_nor

/-- info: 'TDLean.Biology.Helix.law3_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law3_hom

/-- info: 'TDLean.Biology.Helix.generator_order6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.generator_order6

/-- info: 'TDLean.Biology.Helix.encodeHelix_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.encodeHelix_facts

/-- info: 'TDLean.Biology.Helix.strand_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.strand_parity

/-- info: 'TDLean.Biology.Helix.law2_assoc_false' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law2_assoc_false

/-- info: 'TDLean.Biology.Helix.law2_identity_false' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law2_identity_false

/-- info: 'TDLean.Biology.Helix.law2_self_inverse_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law2_self_inverse_false

/-- info: 'TDLean.Biology.Helix.operator_strand_period2_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.operator_strand_period2_false

/-- info: 'TDLean.Biology.Helix.law3_identity_false' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.law3_identity_false

/-- info: 'TDLean.Biology.Helix.double_helix_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.double_helix_inconsistent

/-- info: 'TDLean.Biology.Helix.helixPos_bij' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helixPos_bij

/-- info: 'TDLean.Biology.Helix.helix_op_assoc_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helix_op_assoc_false

/-- info: 'TDLean.Biology.Helix.helix_identity_left_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helix_identity_left_false

/-- info: 'TDLean.Biology.Helix.helix_pos_mod6_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.helix_pos_mod6_false

/-- info: 'TDLean.Biology.Helix.crt_operator_recovery_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.crt_operator_recovery_false

/-- info: 'TDLean.Biology.Helix.crtPos_hom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.crtPos_hom

/-- info: 'TDLean.Biology.Helix.crtPos_bij' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Helix.crtPos_bij

/-- info: 'TDLean.Biology.HelixArith.complement_gates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.complement_gates

/-- info: 'TDLean.Biology.HelixArith.helix_full_subtractor_correct_false' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.helix_full_subtractor_correct_false

/-- info: 'TDLean.Biology.HelixArith.helixFullSubtractor_correct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.helixFullSubtractor_correct

/-- info: 'TDLean.Biology.HelixArith.borrow_is_negb_carry_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.borrow_is_negb_carry_false

/-- info: 'TDLean.Biology.HelixArith.div_loop_correct_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.div_loop_correct_false

/-- info: 'TDLean.Biology.HelixArith.twos_comp_self_is_zero_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.twos_comp_self_is_zero_false

/-- info: 'TDLean.Biology.HelixArith.helix_geq_carry_correct_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.helix_geq_carry_correct_false

/-- info: 'TDLean.Biology.HelixArith.polyHorner_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.polyHorner_two

/-- info: 'TDLean.Biology.HelixArith.allOnes_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.allOnes_value

/-- info: 'TDLean.Biology.HelixArith.addCarryBits_correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.addCarryBits_correct

/-- info: 'TDLean.Biology.HelixArith.addBitsHelix_correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.addBitsHelix_correct

/-- info: 'TDLean.Biology.HelixArith.complement_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.complement_sum

/-- info: 'TDLean.Biology.HelixArith.twos_comp_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.twos_comp_self

/-- info: 'TDLean.Biology.HelixArith.binGcd_eq_gcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.binGcd_eq_gcd

/-- info: 'TDLean.Biology.HelixArith.horner_mod3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.horner_mod3

/-- info: 'TDLean.Biology.HelixArith.filter_mod_six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.filter_mod_six

/-- info: 'TDLean.Biology.HelixArith.mod4_two_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.mod4_two_reads

/-- info: 'TDLean.Biology.HelixArith.carry_decides_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.carry_decides_ge

/-- info: 'TDLean.Biology.HelixArith.remLoop_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.remLoop_lt

/-- info: 'TDLean.Biology.HelixArith.divLoop_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.divLoop_correct

/-- info: 'TDLean.Biology.HelixArith.divLoop_div_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.HelixArith.divLoop_div_mod

/-- info: 'TDLean.Biology.Protein.toInt_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.toInt_op

/-- info: 'TDLean.Biology.Protein.crt_fold_condition_not_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.crt_fold_condition_not_stable

/-- info: 'TDLean.Biology.Protein.op_assoc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.op_assoc

/-- info: 'TDLean.Biology.Protein.left_right_fold' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.left_right_fold

/-- info: 'TDLean.Biology.Protein.stable_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.stable_iff

/-- info: 'TDLean.Biology.Protein.crt_condition_implies_stable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.crt_condition_implies_stable

/-- info: 'TDLean.Biology.Protein.reduce_facts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.reduce_facts

/-- info: 'TDLean.Biology.Protein.protein_prime_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Protein.protein_prime_iff

/-- info: 'TDLean.Biology.Drug.storeBindingSite_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.storeBindingSite_length

/-- info: 'TDLean.Biology.Drug.store_binding_site_sound_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.store_binding_site_sound_false

/-- info: 'TDLean.Biology.Drug.checkAdmet_passes_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.checkAdmet_passes_iff

/-- info: 'TDLean.Biology.Drug.validateTurn_eq_none_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.validateTurn_eq_none_iff

/-- info: 'TDLean.Biology.Drug.l5_dominance_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.l5_dominance_preserved

/-- info: 'TDLean.Biology.Drug.locate_pharmacophore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.locate_pharmacophore

/-- info: 'TDLean.Biology.Drug.derive_molecule_correct_inconsistent' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.derive_molecule_correct_inconsistent

/-- info: 'TDLean.Biology.Drug.hitDiscovery_isSome_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.hitDiscovery_isSome_iff

/-- info: 'TDLean.Biology.Drug.pipeline_no_hallucination' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.pipeline_no_hallucination

/-- info: 'TDLean.Biology.Drug.pipeline_honest_routing' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.pipeline_honest_routing

/-- info: 'TDLean.Biology.Drug.severity_monotone' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.severity_monotone

/-- info: 'TDLean.Biology.Drug.contraindication_facts' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Drug.contraindication_facts

/-- info: 'TDLean.Biology.GeneticCode.generation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.generation

/-- info: 'TDLean.Biology.GeneticCode.spectralWeight_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.spectralWeight_eq

/-- info: 'TDLean.Biology.GeneticCode.spectralWeight_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.spectralWeight_injective

/-- info: 'TDLean.Biology.GeneticCode.complement_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.complement_facts

/-- info: 'TDLean.Biology.GeneticCode.base_editors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.base_editors

/-- info: 'TDLean.Biology.GeneticCode.kd_range' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.kd_range

/-- info: 'TDLean.Biology.GeneticCode.codonSign_eq_kd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.codonSign_eq_kd

/-- info: 'TDLean.Biology.GeneticCode.ordered_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.ordered_iff

/-- info: 'TDLean.Biology.GeneticCode.translate_surjective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.translate_surjective

/-- info: 'TDLean.Biology.GeneticCode.stop_codons' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.stop_codons

/-- info: 'TDLean.Biology.GeneticCode.middle_weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.middle_weak

/-- info: 'TDLean.Biology.GeneticCode.middle_strong_exceptions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.middle_strong_exceptions

/-- info: 'TDLean.Biology.GeneticCode.middle_rule_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.middle_rule_count

/-- info: 'TDLean.Biology.GeneticCode.purine_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.purine_pair

/-- info: 'TDLean.Biology.GeneticCode.wobble_preserves_sign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.wobble_preserves_sign

/-- info: 'TDLean.Biology.GeneticCode.wobble_safe_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.wobble_safe_count

/-- info: 'TDLean.Biology.GeneticCode.wobble_sign_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.wobble_sign_false

/-- info: 'TDLean.Biology.GeneticCode.wobble_synonymous_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.GeneticCode.wobble_synonymous_false

/-- info: 'TDLean.Biology.BioCategory.bioproto_is_category' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.bioproto_is_category

/-- info: 'TDLean.Biology.BioCategory.iso_equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.iso_equivalence

/-- info: 'TDLean.Biology.BioCategory.selfReferential_trivial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.selfReferential_trivial

/-- info: 'TDLean.Biology.BioCategory.residues_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.residues_preserved

/-- info: 'TDLean.Biology.BioCategory.flipAt_changes_sign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.flipAt_changes_sign

/-- info: 'TDLean.Biology.BioCategory.signFlip_breaks_selfMap' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.signFlip_breaks_selfMap

/-- info: 'TDLean.Biology.BioCategory.isoInvariant' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.isoInvariant

/-- info: 'TDLean.Biology.BioCategory.signFlip_not_iso' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.signFlip_not_iso

/-- info: 'TDLean.Biology.BioCategory.iso_swap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.iso_swap

/-- info: 'TDLean.Biology.BioCategory.signEquivBool_ops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.signEquivBool_ops

/-- info: 'TDLean.Biology.BioCategory.vec_ops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.vec_ops

/-- info: 'TDLean.Biology.BioCategory.shared_interface_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.shared_interface_correct

/-- info: 'TDLean.Biology.BioCategory.morphism_into_meet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.morphism_into_meet

/-- info: 'TDLean.Biology.BioCategory.neg_core_ne_interface' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.neg_core_ne_interface

/-- info: 'TDLean.Biology.BioCategory.mutate_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.mutate_facts

/-- info: 'TDLean.Biology.BioCategory.double_mutation_involution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.double_mutation_involution

/-- info: 'TDLean.Biology.BioCategory.agreement_facts' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.agreement_facts

/-- info: 'TDLean.Biology.BioCategory.morphismStability_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.morphismStability_cases

/-- info: 'TDLean.Biology.BioCategory.tower_converges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.tower_converges

/-- info: 'TDLean.Biology.BioCategory.category_self_application' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.BioCategory.category_self_application

/-- info: 'TDLean.Biology.Spectral.sequenceSpace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.sequenceSpace

/-- info: 'TDLean.Biology.Spectral.physicochemicalObservable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.physicochemicalObservable

/-- info: 'TDLean.Biology.Spectral.diracOperator' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.diracOperator

/-- info: 'TDLean.Biology.Spectral.spectralTripleWellFormed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.spectralTripleWellFormed

/-- info: 'TDLean.Biology.Spectral.selfReferentiality_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.selfReferentiality_false

/-- info: 'TDLean.Biology.Spectral.selfReferentiality_bounded' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.selfReferentiality_bounded

/-- info: 'TDLean.Biology.Spectral.stability_calculus' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.stability_calculus

/-- info: 'TDLean.Biology.Spectral.gershgorin_certificate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Spectral.gershgorin_certificate

/-- info: 'TDLean.Biology.Dirac.rat_laws' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.rat_laws

/-- info: 'TDLean.Biology.Dirac.commutator_facts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.commutator_facts

/-- info: 'TDLean.Biology.Dirac.commutator_jacobi_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.commutator_jacobi_false

/-- info: 'TDLean.Biology.Dirac.spectral_gap_nonneg_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.spectral_gap_nonneg_false

/-- info: 'TDLean.Biology.Dirac.larger_gap_harder_to_perturb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.larger_gap_harder_to_perturb

/-- info: 'TDLean.Biology.Dirac.risk_eq_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.risk_eq_norm

/-- info: 'TDLean.Biology.Dirac.risk_le_one_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.risk_le_one_false

/-- info: 'TDLean.Biology.Dirac.connes_bound_exists_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.connes_bound_exists_false

/-- info: 'TDLean.Biology.Dirac.connes_bound_monotone_in_score' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.connes_bound_monotone_in_score

/-- info: 'TDLean.Biology.Dirac.discSep_symm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.discSep_symm

/-- info: 'TDLean.Biology.Dirac.dominant_row_positive_center' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.dominant_row_positive_center

/-- info: 'TDLean.Biology.Dirac.high_hydrophobicity_implies_ordered_false' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.high_hydrophobicity_implies_ordered_false

/-- info: 'TDLean.Biology.Dirac.gap_monotone_in_hydrophobicity_false' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Biology.Dirac.gap_monotone_in_hydrophobicity_false
