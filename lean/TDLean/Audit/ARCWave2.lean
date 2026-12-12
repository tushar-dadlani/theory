/-
  TDLean.Audit.ARCWave2 -- axiom guards for: ARC-AGI -- wave 2 (`arc-agi/`: benchmarks, solvers, reader, side files).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.ARC.Bench
import TDLean.ARC.BenchCompositional
import TDLean.ARC.Soundness
import TDLean.ARC.Lifting
import TDLean.ARC.Integrated
import TDLean.ARC.Reader
import TDLean.ARC.Landscape
import TDLean.ARC.GHSBridge
import TDLean.ARC.Semiprime
import TDLean.ARC.AIMO
import TDLean.ARC.Period6
import TDLean.ARC.Fredholm

/-! ### ARC-AGI -- wave 2 (`arc-agi/`: benchmarks, solvers, reader, side files)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.ARC.Bench.parseGrid_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.parseGrid_eq

/-- info: 'TDLean.ARC.Bench.lookupThen_bind' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.lookupThen_bind

/-- info: 'TDLean.ARC.Bench.lookupThen_demo_input' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.lookupThen_demo_input

/-- info: 'TDLean.ARC.Bench.benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.benchmark_ok

/-- info: 'TDLean.ARC.Bench.demoLookupSolver_miss' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.demoLookupSolver_miss

/-- info: 'TDLean.ARC.Bench.component_benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.component_benchmark_ok

/-- info: 'TDLean.ARC.Bench.countToColor_not_components' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.countToColor_not_components

/-- info: 'TDLean.ARC.Bench.component_count_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.component_count_overflow

/-- info: 'TDLean.ARC.Bench.component_dims' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.component_dims

/-- info: 'TDLean.ARC.Bench.fill_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.fill_idempotent

/-- info: 'TDLean.ARC.Bench.negative_benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.negative_benchmark_ok

/-- info: 'TDLean.ARC.Bench.no_demos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.no_demos

/-- info: 'TDLean.ARC.Bench.taskN7_demos_consistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.taskN7_demos_consistent

/-- info: 'TDLean.ARC.Bench.shifted_transpose_transpose' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.shifted_transpose_transpose

/-- info: 'TDLean.ARC.Bench.cascade_out_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.cascade_out_eq

/-- info: 'TDLean.ARC.Bench.cascade_flipH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Bench.cascade_flipH

/-- info: 'TDLean.ARC.BenchCompositional.compose_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.compose_laws

/-- info: 'TDLean.ARC.BenchCompositional.eval_composeList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.eval_composeList

/-- info: 'TDLean.ARC.BenchCompositional.replicate_involution_even' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.replicate_involution_even

/-- info: 'TDLean.ARC.BenchCompositional.replicate_involution_odd' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.replicate_involution_odd

/-- info: 'TDLean.ARC.BenchCompositional.involutions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.involutions

/-- info: 'TDLean.ARC.BenchCompositional.compositional_benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.compositional_benchmark_ok

/-- info: 'TDLean.ARC.BenchCompositional.compositional_plans_fail_demos' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.compositional_plans_fail_demos

/-- info: 'TDLean.ARC.BenchCompositional.consensus_parity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.consensus_parity

/-- info: 'TDLean.ARC.BenchCompositional.no_single_fit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.no_single_fit

/-- info: 'TDLean.ARC.BenchCompositional.corpus_benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.corpus_benchmark_ok

/-- info: 'TDLean.ARC.BenchCompositional.corpus_taskC_raw_wrong' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.corpus_taskC_raw_wrong

/-- info: 'TDLean.ARC.BenchCompositional.mixed_benchmark_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.mixed_benchmark_ok

/-- info: 'TDLean.ARC.BenchCompositional.mixed_plans_fit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.mixed_plans_fit

/-- info: 'TDLean.ARC.BenchCompositional.geometric_fixes_singleton' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.geometric_fixes_singleton

/-- info: 'TDLean.ARC.BenchCompositional.count_flip_invariant' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.count_flip_invariant

/-- info: 'TDLean.ARC.BenchCompositional.count_transpose_demo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.BenchCompositional.count_transpose_demo

/-- info: 'TDLean.ARC.Soundness.detection_is_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.detection_is_sound

/-- info: 'TDLean.ARC.Soundness.detect_never' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.detect_never

/-- info: 'TDLean.ARC.Soundness.two_demos_consensus_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.two_demos_consensus_sound

/-- info: 'TDLean.ARC.Soundness.self_and_flipH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.self_and_flipH

/-- info: 'TDLean.ARC.Soundness.ground_truth_generalization_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.ground_truth_generalization_false

/-- info: 'TDLean.ARC.Soundness.identifiable_recovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.identifiable_recovers

/-- info: 'TDLean.ARC.Soundness.identifiable_generalizes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.identifiable_generalizes

/-- info: 'TDLean.ARC.Soundness.identifiable_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.identifiable_example

/-- info: 'TDLean.ARC.Soundness.atomic_classification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.atomic_classification

/-- info: 'TDLean.ARC.Soundness.stubs_are_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Soundness.stubs_are_identity

/-- info: 'TDLean.ARC.Lifting.color_consistent_iff_nat_consistent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.color_consistent_iff_nat_consistent

/-- info: 'TDLean.ARC.Lifting.serializeGrid_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.serializeGrid_inj

/-- info: 'TDLean.ARC.Lifting.kleisliColor_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.kleisliColor_eq

/-- info: 'TDLean.ARC.Lifting.demo_recovery_soundness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.demo_recovery_soundness

/-- info: 'TDLean.ARC.Lifting.ith_demo_recovery_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.ith_demo_recovery_false

/-- info: 'TDLean.ARC.Lifting.soundness_lifts_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.soundness_lifts_general

/-- info: 'TDLean.ARC.Lifting.bind_converse_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.bind_converse_false

/-- info: 'TDLean.ARC.Lifting.natSoundFor_vacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.natSoundFor_vacuous

/-- info: 'TDLean.ARC.Lifting.eval_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.eval_entries

/-- info: 'TDLean.ARC.Lifting.bind_transform_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.bind_transform_exact

/-- info: 'TDLean.ARC.Lifting.soundness_lifts_for_transform_solver' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.soundness_lifts_for_transform_solver

/-- info: 'TDLean.ARC.Lifting.involutions_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.involutions_lift

/-- info: 'TDLean.ARC.Lifting.concrete_checks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.concrete_checks

/-- info: 'TDLean.ARC.Lifting.bind_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.bind_identity

/-- info: 'TDLean.ARC.Lifting.runTask_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.runTask_length

/-- info: 'TDLean.ARC.Lifting.runTask_recovers_demo_test' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Lifting.runTask_recovers_demo_test

/-- info: 'TDLean.ARC.Integrated.demoToTransform_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.demoToTransform_self

/-- info: 'TDLean.ARC.Integrated.demoToTransform_flipH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.demoToTransform_flipH

/-- info: 'TDLean.ARC.Integrated.demoToTransform_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.demoToTransform_sound

/-- info: 'TDLean.ARC.Integrated.stubs_never_detected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.stubs_never_detected

/-- info: 'TDLean.ARC.Integrated.solver_first_demo_recovery' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.solver_first_demo_recovery

/-- info: 'TDLean.ARC.Integrated.solver_empty_demos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.solver_empty_demos

/-- info: 'TDLean.ARC.Integrated.demo_composition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.demo_composition

/-- info: 'TDLean.ARC.Integrated.solver_AST_size_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.solver_AST_size_bound

/-- info: 'TDLean.ARC.Integrated.composition_generalization_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.composition_generalization_false

/-- info: 'TDLean.ARC.Integrated.output_out_of_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.output_out_of_range

/-- info: 'TDLean.ARC.Integrated.example_task_solved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Integrated.example_task_solved

/-- info: 'TDLean.ARC.Reader.natToColor_eq_some' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.natToColor_eq_some

/-- info: 'TDLean.ARC.Reader.natToColor_isSome' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.natToColor_isSome

/-- info: 'TDLean.ARC.Reader.parseRow_eq_some_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parseRow_eq_some_iff

/-- info: 'TDLean.ARC.Reader.parseGrid_eq_some_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parseGrid_eq_some_iff

/-- info: 'TDLean.ARC.Reader.parseGrid_isSome_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parseGrid_isSome_iff

/-- info: 'TDLean.ARC.Reader.parse_accepts_ragged' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parse_accepts_ragged

/-- info: 'TDLean.ARC.Reader.parseTask_isSome_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parseTask_isSome_iff

/-- info: 'TDLean.ARC.Reader.parse_then_run' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.parse_then_run

/-- info: 'TDLean.ARC.Reader.example_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Reader.example_run

/-- info: 'TDLean.ARC.Landscape.absorb_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.absorb_spec

/-- info: 'TDLean.ARC.Landscape.kernel_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.kernel_mono

/-- info: 'TDLean.ARC.Landscape.mutual_visibility_solves' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.mutual_visibility_solves

/-- info: 'TDLean.ARC.Landscape.absorb_keeps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.absorb_keeps

/-- info: 'TDLean.ARC.Landscape.absorb_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.absorb_two

/-- info: 'TDLean.ARC.Landscape.depth_zero_kernel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.depth_zero_kernel

/-- info: 'TDLean.ARC.Landscape.depth_kernel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.depth_kernel

/-- info: 'TDLean.ARC.Landscape.task_depth_not_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.task_depth_not_unique

/-- info: 'TDLean.ARC.Landscape.absorb_comm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.absorb_comm

/-- info: 'TDLean.ARC.Landscape.coords_sorted' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Landscape.coords_sorted

/-- info: 'TDLean.ARC.GHSBridge.GNat.isEmpty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.GNat.isEmpty

/-- info: 'TDLean.ARC.GHSBridge.zero_witness_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.zero_witness_false

/-- info: 'TDLean.ARC.GHSBridge.GInt.isEmpty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.GInt.isEmpty

/-- info: 'TDLean.ARC.GHSBridge.GHS_solves_ARC_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.GHS_solves_ARC_false

/-- info: 'TDLean.ARC.GHSBridge.feedback_converges_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.feedback_converges_false

/-- info: 'TDLean.ARC.GHSBridge.exists_fit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.exists_fit_iff

/-- info: 'TDLean.ARC.GHSBridge.not_unique_rule' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.not_unique_rule

/-- info: 'TDLean.ARC.GHSBridge.arc_has_unique_rule_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GHSBridge.arc_has_unique_rule_false

/-- info: 'TDLean.ARC.Semiprime.examples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.examples

/-- info: 'TDLean.ARC.Semiprime.factor_theorem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.factor_theorem

/-- info: 'TDLean.ARC.Semiprime.consistent_predicts_correctly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.consistent_predicts_correctly

/-- info: 'TDLean.ARC.Semiprime.IsSemiprime.length' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.IsSemiprime.length

/-- info: 'TDLean.ARC.Semiprime.semiprime_21' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.semiprime_21

/-- info: 'TDLean.ARC.Semiprime.not_semiprime' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Semiprime.not_semiprime

/-- info: 'TDLean.ARC.AIMO.encodePair_not_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.encodePair_not_injective

/-- info: 'TDLean.ARC.AIMO.reference_certs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.reference_certs

/-- info: 'TDLean.ARC.AIMO.posAxis_I_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.posAxis_I_iff

/-- info: 'TDLean.ARC.AIMO.encodePair_of_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.encodePair_of_gap

/-- info: 'TDLean.ARC.AIMO.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.encode_decode

/-- info: 'TDLean.ARC.AIMO.gap_eq_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.gap_eq_dist

/-- info: 'TDLean.ARC.AIMO.gap_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.gap_comm

/-- info: 'TDLean.ARC.AIMO.gap_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.gap_parity

/-- info: 'TDLean.ARC.AIMO.bitLength_comment_wrong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.bitLength_comment_wrong

/-- info: 'TDLean.ARC.AIMO.encode_injective' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.encode_injective

/-- info: 'TDLean.ARC.AIMO.decode_encode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.decode_encode

/-- info: 'TDLean.ARC.AIMO.gap_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.gap_zero_iff

/-- info: 'TDLean.ARC.AIMO.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.roundtrip

/-- info: 'TDLean.ARC.AIMO.even_gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.even_gap_iff

/-- info: 'TDLean.ARC.AIMO.bitLength_eq_log' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.AIMO.bitLength_eq_log

/-- info: 'TDLean.ARC.Period6.assignRole_even' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.assignRole_even

/-- info: 'TDLean.ARC.Period6.assignRole_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.assignRole_odd

/-- info: 'TDLean.ARC.Period6.order_separates_phases_by_f2' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.order_separates_phases_by_f2

/-- info: 'TDLean.ARC.Period6.embed_preserves_seeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.embed_preserves_seeds

/-- info: 'TDLean.ARC.Period6.phi_one_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.phi_one_cell

/-- info: 'TDLean.ARC.Period6.order_step_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Period6.order_step_perm

/-- info: 'TDLean.ARC.Fredholm.and_commutes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.and_commutes

/-- info: 'TDLean.ARC.Fredholm.covers_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.covers_mono

/-- info: 'TDLean.ARC.Fredholm.predicateEqb_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.predicateEqb_iff

/-- info: 'TDLean.ARC.Fredholm.composeNoncomm_holds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.composeNoncomm_holds

/-- info: 'TDLean.ARC.Fredholm.synthesize_sound_inconsistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.synthesize_sound_inconsistent

/-- info: 'TDLean.ARC.Fredholm.predicate_minimality_inconsistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.predicate_minimality_inconsistent

/-- info: 'TDLean.ARC.Fredholm.taskEqb_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.taskEqb_iff

/-- info: 'TDLean.ARC.Fredholm.removeTask_length' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.removeTask_length

/-- info: 'TDLean.ARC.Fredholm.mem_removeTask' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.mem_removeTask

/-- info: 'TDLean.ARC.Fredholm.transition_decreases_remaining' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.transition_decreases_remaining

/-- info: 'TDLean.ARC.Fredholm.index_changes_by_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.index_changes_by_one

/-- info: 'TDLean.ARC.Fredholm.partition_preserved' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.partition_preserved

/-- info: 'TDLean.ARC.Fredholm.process_terminates' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.process_terminates

/-- info: 'TDLean.ARC.Fredholm.process_own_remaining' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.process_own_remaining

/-- info: 'TDLean.ARC.Fredholm.classifier_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.classifier_exists

/-- info: 'TDLean.ARC.Fredholm.lift_preserves_coverage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.lift_preserves_coverage

/-- info: 'TDLean.ARC.Fredholm.godel_sequence_covers' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fredholm.godel_sequence_covers
