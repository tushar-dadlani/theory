/-
  TDLean.Audit.FoundationsWave1 -- axiom guards for: Foundations -- wave 1 (00-foundations: diagonal, axiom sets, tables).

  Part of the roll-call (see TDLean/Audit.lean's header); a separate module so that
  adding it does not re-elaborate the existing guards. Every headline is at tier L1
  or below.
-/
import TDLean.Foundations.Diagonal
import TDLean.Foundations.AxiomSets
import TDLean.Foundations.Tables

/-! ### Foundations -- wave 1 (00-foundations: diagonal, axiom sets, tables)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Foundations.Diagonal.lawvere' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.lawvere

/-- info: 'TDLean.Foundations.Diagonal.not_surjective_prop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.not_surjective_prop

/-- info: 'TDLean.Foundations.Diagonal.fixedPoint_of_reflexive' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.fixedPoint_of_reflexive

/-- info: 'TDLean.Foundations.Diagonal.subsingleton_of_reflexive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.subsingleton_of_reflexive

/-- info: 'TDLean.Foundations.Diagonal.subsingleton_of_diagonal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.subsingleton_of_diagonal

/-- info: 'TDLean.Foundations.Diagonal.unique_of_diagonal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.unique_of_diagonal

/-- info: 'TDLean.Foundations.Diagonal.naive_comprehension_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.naive_comprehension_false

/-- info: 'TDLean.Foundations.Diagonal.tset_interface_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.tset_interface_false

/-- info: 'TDLean.Foundations.Diagonal.godel_of_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.godel_of_sound

/-- info: 'TDLean.Foundations.Diagonal.godel_of_explosive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.godel_of_explosive

/-- info: 'TDLean.Foundations.Diagonal.retraction_iff_surjective' depends on axioms:
[Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.retraction_iff_surjective

/-- info: 'TDLean.Foundations.Diagonal.retraction_of_injective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.retraction_of_injective

/-- info: 'TDLean.Foundations.Diagonal.range_eq_fixedPoints_of_idempotent' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.range_eq_fixedPoints_of_idempotent

/-- info: 'TDLean.Foundations.Diagonal.iff_of_gap_dual' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.iff_of_gap_dual

/-- info: 'TDLean.Foundations.Diagonal.unique_fun_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.unique_fun_iff

/-- info: 'TDLean.Foundations.Diagonal.not_surjective_to_prod_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Diagonal.not_surjective_to_prod_self

/-- info: 'TDLean.Foundations.AxiomSets.DeclaredContradiction.false' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.DeclaredContradiction.false

/-- info: 'TDLean.Foundations.AxiomSets.declaredContradiction_minus_godel_second' does not depend on
any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.declaredContradiction_minus_godel_second

/-- info: 'TDLean.Foundations.AxiomSets.cascade_A1_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.cascade_A1_false

/-- info: 'TDLean.Foundations.AxiomSets.GodelianSpaceAxioms.not_consistent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.GodelianSpaceAxioms.not_consistent

/-- info: 'TDLean.Foundations.AxiomSets.CollapseStabilityAxioms.not_consistent_F_C' does not depend
on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.CollapseStabilityAxioms.not_consistent_F_C

/-- info: 'TDLean.Foundations.AxiomSets.CollapseAxioms.proves_nothing' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.CollapseAxioms.proves_nothing

/-- info: 'TDLean.Foundations.AxiomSets.CollapseAxioms.not_contains' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.CollapseAxioms.not_contains

/-- info: 'TDLean.Foundations.AxiomSets.FS.F1_boundary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.FS.F1_boundary

/-- info: 'TDLean.Foundations.AxiomSets.FS.F0_boundary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.FS.F0_boundary

/-- info: 'TDLean.Foundations.AxiomSets.cause_perturbation_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.cause_perturbation_false

/-- info: 'TDLean.Foundations.AxiomSets.effect_perturbation_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.effect_perturbation_false

/-- info: 'TDLean.Foundations.AxiomSets.self_observation_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.self_observation_false

/-- info: 'TDLean.Foundations.AxiomSets.kernel_erase_empty_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.kernel_erase_empty_iff

/-- info: 'TDLean.Foundations.AxiomSets.godel_gap_approached_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.AxiomSets.godel_gap_approached_false

/-- info: 'TDLean.Foundations.Tables.law3_eq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.law3_eq_add

/-- info: 'TDLean.Foundations.Tables.law3_identity_C' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.law3_identity_C

/-- info: 'TDLean.Foundations.Tables.law3_A_not_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.law3_A_not_identity

/-- info: 'TDLean.Foundations.Tables.gap_close_step_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.gap_close_step_false

/-- info: 'TDLean.Foundations.Tables.law2_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.law2_not_assoc

/-- info: 'TDLean.Foundations.Tables.law2_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.law2_self

/-- info: 'TDLean.Foundations.Tables.collapse_breaks_oscillation_false' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.collapse_breaks_oscillation_false

/-- info: 'TDLean.Foundations.Tables.collapse_breaks_oscillation_true' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.collapse_breaks_oscillation_true

/-- info: 'TDLean.Foundations.Tables.kernel_is_generated_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.kernel_is_generated_false

/-- info: 'TDLean.Foundations.Tables.dr_plus_M5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.dr_plus_M5

/-- info: 'TDLean.Foundations.Tables.mod_shift_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.mod_shift_delta

/-- info: 'TDLean.Foundations.Tables.bridge_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.bridge_hom

/-- info: 'TDLean.Foundations.Tables.gdIterate_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.gdIterate_eq

/-- info: 'TDLean.Foundations.Tables.gdIterate_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.gdIterate_tendsto

/-- info: 'TDLean.Foundations.Tables.phi_self_similar' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.phi_self_similar

/-- info: 'TDLean.Foundations.Tables.phi_times_phi_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.phi_times_phi_conj

/-- info: 'TDLean.Foundations.Tables.hodge_coord_is_fixed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.hodge_coord_is_fixed

/-- info: 'TDLean.Foundations.Tables.phi_exponent_lt_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.phi_exponent_lt_one

/-- info: 'TDLean.Foundations.Tables.hopf_map_mem_sphere' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.hopf_map_mem_sphere

/-- info: 'TDLean.Foundations.Tables.not_injective_of_finite_hash' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.not_injective_of_finite_hash

/-- info: 'TDLean.Foundations.Tables.identity_binding' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.Tables.identity_binding
