/-
  TDLean.Audit.ARCWave1 -- axiom guards for: ARC-AGI -- wave 1 (`arc-agi/`: grid core, geometry, grammars, components, categories).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.ARC.Grid
import TDLean.ARC.Geometry
import TDLean.ARC.GeometryBench
import TDLean.ARC.Fiber
import TDLean.ARC.Homomorphism
import TDLean.ARC.Gauge
import TDLean.ARC.Sphere
import TDLean.ARC.Grammar
import TDLean.ARC.Derivation
import TDLean.ARC.Components
import TDLean.ARC.ComponentRules
import TDLean.ARC.Categorical
import TDLean.ARC.TaskCategory
import TDLean.ARC.TwoCategory
import TDLean.ARC.Kleisli

/-! ### ARC-AGI -- wave 1 (`arc-agi/`: grid core, geometry, grammars, components, categories)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.ARC.gridEqb_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.gridEqb_iff

/-- info: 'TDLean.ARC.flipH_flipH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.flipH_flipH

/-- info: 'TDLean.ARC.flipV_flipV' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.flipV_flipV

/-- info: 'TDLean.ARC.flipH_flipV' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.flipH_flipV

/-- info: 'TDLean.ARC.rotate180_rotate180' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.rotate180_rotate180

/-- info: 'TDLean.ARC.rows_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.rows_preserved

/-- info: 'TDLean.ARC.transpose_eq_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.transpose_eq_cols

/-- info: 'TDLean.ARC.transpose_transpose' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.transpose_transpose

/-- info: 'TDLean.ARC.transpose_transpose_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.transpose_transpose_false

/-- info: 'TDLean.ARC.transpose_flipV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.transpose_flipV

/-- info: 'TDLean.ARC.transpose_flipH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.transpose_flipH

/-- info: 'TDLean.ARC.rotate90_rotate90' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.rotate90_rotate90

/-- info: 'TDLean.ARC.rotate90_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.rotate90_four

/-- info: 'TDLean.ARC.rotate270_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.rotate270_eq

/-- info: 'TDLean.ARC.d4_faithful' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.d4_faithful

/-- info: 'TDLean.ARC.deserialize_serialize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.deserialize_serialize

/-- info: 'TDLean.ARC.serialize_deserialize_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.serialize_deserialize_iff

/-- info: 'TDLean.ARC.demoLookup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.demoLookup_eq

/-- info: 'TDLean.ARC.Geometry.d4_involutions' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.d4_involutions

/-- info: 'TDLean.ARC.Geometry.d4_not_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.d4_not_comm

/-- info: 'TDLean.ARC.Geometry.gaussian_units_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.gaussian_units_comm

/-- info: 'TDLean.ARC.Geometry.detectGeometric_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.detectGeometric_sound

/-- info: 'TDLean.ARC.Geometry.detectGeometric_unknown_iff' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.detectGeometric_unknown_iff

/-- info: 'TDLean.ARC.Geometry.detectGeometric_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.detectGeometric_self

/-- info: 'TDLean.ARC.Geometry.deriveFunction_demo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.deriveFunction_demo

/-- info: 'TDLean.ARC.Geometry.deriveFunction_flipH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.deriveFunction_flipH

/-- info: 'TDLean.ARC.Geometry.deriveFunction_rotate180' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.deriveFunction_rotate180

/-- info: 'TDLean.ARC.Geometry.antiTranspose_involutive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.antiTranspose_involutive

/-- info: 'TDLean.ARC.Geometry.mul_sqrt_i_not_involutive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.mul_sqrt_i_not_involutive

/-- info: 'TDLean.ARC.Geometry.swap_eq_I_mul_conj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.swap_eq_I_mul_conj

/-- info: 'TDLean.ARC.Geometry.I_mul_conj_involutive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Geometry.I_mul_conj_involutive

/-- info: 'TDLean.ARC.GeometryBench.parseGrid_serialize' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.parseGrid_serialize

/-- info: 'TDLean.ARC.GeometryBench.parseGrid_ten' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.parseGrid_ten

/-- info: 'TDLean.ARC.GeometryBench.first_demo_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.first_demo_only

/-- info: 'TDLean.ARC.GeometryBench.tasks_correct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.tasks_correct

/-- info: 'TDLean.ARC.GeometryBench.detects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.detects

/-- info: 'TDLean.ARC.GeometryBench.antiTranspose_not_detected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.antiTranspose_not_detected

/-- info: 'TDLean.ARC.GeometryBench.detection_ambiguous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.detection_ambiguous

/-- info: 'TDLean.ARC.GeometryBench.demoToTransform_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.demoToTransform_spec

/-- info: 'TDLean.ARC.GeometryBench.kleisliFull_demo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.kleisliFull_demo

/-- info: 'TDLean.ARC.GeometryBench.seven_not_closed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.GeometryBench.seven_not_closed

/-- info: 'TDLean.ARC.Fiber.realizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.realizes

/-- info: 'TDLean.ARC.Fiber.d4_faithful' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_faithful

/-- info: 'TDLean.ARC.Fiber.d4_inverses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_inverses

/-- info: 'TDLean.ARC.Fiber.colCount_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.colCount_const

/-- info: 'TDLean.ARC.Fiber.d4_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_total

/-- info: 'TDLean.ARC.Fiber.realizes_cells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.realizes_cells

/-- info: 'TDLean.ARC.Fiber.allPositions_complete' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.allPositions_complete

/-- info: 'TDLean.ARC.Fiber.d4_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_closed

/-- info: 'TDLean.ARC.Fiber.d4_relations' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_relations

/-- info: 'TDLean.ARC.Fiber.fiberOfPerm_compose' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.fiberOfPerm_compose

/-- info: 'TDLean.ARC.Fiber.fiberId_laws' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.fiberId_laws

/-- info: 'TDLean.ARC.Fiber.rowCount_fiberOfPerm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.rowCount_fiberOfPerm

/-- info: 'TDLean.ARC.Fiber.d4_colCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Fiber.d4_colCount

/-- info: 'TDLean.ARC.Homomorphism.transpose_not_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.transpose_not_injective

/-- info: 'TDLean.ARC.Homomorphism.eval_composeList_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.eval_composeList_append

/-- info: 'TDLean.ARC.Homomorphism.kleisliFull_no_lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.kleisliFull_no_lookup

/-- info: 'TDLean.ARC.Homomorphism.demoLookup_misses_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.demoLookup_misses_iff

/-- info: 'TDLean.ARC.Homomorphism.two_flip_demos_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.two_flip_demos_cancel

/-- info: 'TDLean.ARC.Homomorphism.color_flipH_double_is_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.color_flipH_double_is_identity

/-- info: 'TDLean.ARC.Homomorphism.nAxis_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.nAxis_append

/-- info: 'TDLean.ARC.Homomorphism.full_homomorphism' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.full_homomorphism

/-- info: 'TDLean.ARC.Homomorphism.kleisliFull_factors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.kleisliFull_factors

/-- info: 'TDLean.ARC.Homomorphism.taskMorphism_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.taskMorphism_id

/-- info: 'TDLean.ARC.Homomorphism.demoLookup_append_none' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Homomorphism.demoLookup_append_none

/-- info: 'TDLean.ARC.Gauge.idMap_isPerm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.idMap_isPerm

/-- info: 'TDLean.ARC.Gauge.swap01_isPerm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.swap01_isPerm

/-- info: 'TDLean.ARC.Gauge.gauge_action_compose_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.gauge_action_compose_false

/-- info: 'TDLean.ARC.Gauge.gauge_unit_unique_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.gauge_unit_unique_false

/-- info: 'TDLean.ARC.Gauge.transpose_colorBlind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.transpose_colorBlind

/-- info: 'TDLean.ARC.Gauge.colorOrder_three_cycle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.colorOrder_three_cycle

/-- info: 'TDLean.ARC.Gauge.gauge_preserves_dimension' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.gauge_preserves_dimension

/-- info: 'TDLean.ARC.Gauge.gauge_unit_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.gauge_unit_unique

/-- info: 'TDLean.ARC.Gauge.d4_colorBlind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.d4_colorBlind

/-- info: 'TDLean.ARC.Gauge.applyColor_idMap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.applyColor_idMap

/-- info: 'TDLean.ARC.Gauge.gauge_action_compose' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Gauge.gauge_action_compose

/-- info: 'TDLean.ARC.Sphere.counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.counts

/-- info: 'TDLean.ARC.Sphere.involutory_closure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.involutory_closure

/-- info: 'TDLean.ARC.Sphere.rank_map_exists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.rank_map_exists

/-- info: 'TDLean.ARC.Sphere.self_compose' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.self_compose

/-- info: 'TDLean.ARC.Sphere.antipodal_ne_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.antipodal_ne_square

/-- info: 'TDLean.ARC.Sphere.antipodal_not_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.antipodal_not_hom

/-- info: 'TDLean.ARC.Sphere.phaseOp_eq_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.phaseOp_eq_mul

/-- info: 'TDLean.ARC.Sphere.phaseOp_comm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.phaseOp_comm

/-- info: 'TDLean.ARC.Sphere.phaseOp_assoc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.phaseOp_assoc

/-- info: 'TDLean.ARC.Sphere.antipodal_facts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Sphere.antipodal_facts

/-- info: 'TDLean.ARC.Grammar.nonterminal_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.nonterminal_count

/-- info: 'TDLean.ARC.Grammar.steps_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.steps_trans

/-- info: 'TDLean.ARC.Grammar.row_derives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.row_derives

/-- info: 'TDLean.ARC.Grammar.grid_derives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.grid_derives

/-- info: 'TDLean.ARC.Grammar.task_derives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.task_derives

/-- info: 'TDLean.ARC.Grammar.encode_task_terminals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.encode_task_terminals

/-- info: 'TDLean.ARC.Grammar.language_start_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.language_start_iff

/-- info: 'TDLean.ARC.Grammar.encode_task_in_language_any' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.encode_task_in_language_any

/-- info: 'TDLean.ARC.Grammar.encode_task_not_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.encode_task_not_injective

/-- info: 'TDLean.ARC.Grammar.axis_counts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.axis_counts

/-- info: 'TDLean.ARC.Grammar.allColors_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.allColors_spec

/-- info: 'TDLean.ARC.Grammar.phase_partition' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.phase_partition

/-- info: 'TDLean.ARC.Grammar.cgrid_derives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.cgrid_derives

/-- info: 'TDLean.ARC.Grammar.color_language_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.color_language_iff

/-- info: 'TDLean.ARC.Grammar.recolor_grid_still_derives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.recolor_grid_still_derives

/-- info: 'TDLean.ARC.Grammar.swapC1C5_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.swapC1C5_spec

/-- info: 'TDLean.ARC.Grammar.row_phase_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.row_phase_partition

/-- info: 'TDLean.ARC.Grammar.eval_functor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.eval_functor

/-- info: 'TDLean.ARC.Grammar.normalize_preserves' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.normalize_preserves

/-- info: 'TDLean.ARC.Grammar.normalize_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.normalize_normalize

/-- info: 'TDLean.ARC.Grammar.placeholders_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.placeholders_collapse

/-- info: 'TDLean.ARC.Grammar.count_to_color_counts_rows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.count_to_color_counts_rows

/-- info: 'TDLean.ARC.Grammar.rebuild_apply_correspondence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.rebuild_apply_correspondence

/-- info: 'TDLean.ARC.Grammar.all_bracketings_n3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Grammar.all_bracketings_n3

/-- info: 'TDLean.ARC.Derivation.deriveFunction_recovers_demo' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.deriveFunction_recovers_demo

/-- info: 'TDLean.ARC.Derivation.deriveFunction_recolor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.deriveFunction_recolor

/-- info: 'TDLean.ARC.Derivation.flip_not_generalised' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.flip_not_generalised

/-- info: 'TDLean.ARC.Derivation.deriveMulti_recovers_first' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.deriveMulti_recovers_first

/-- info: 'TDLean.ARC.Derivation.deriveMulti_recovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.deriveMulti_recovers

/-- info: 'TDLean.ARC.Derivation.recolorGrid_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.recolorGrid_self

/-- info: 'TDLean.ARC.Derivation.detectFamily_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.detectFamily_self

/-- info: 'TDLean.ARC.Derivation.applyNRule_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.applyNRule_self

/-- info: 'TDLean.ARC.Derivation.apply_recolor_only_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.apply_recolor_only_self

/-- info: 'TDLean.ARC.Derivation.deriveFunctionN_recovers_demo' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.deriveFunctionN_recovers_demo

/-- info: 'TDLean.ARC.Derivation.self_demo_applies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.self_demo_applies

/-- info: 'TDLean.ARC.Derivation.nrule_fires_same_shape' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.nrule_fires_same_shape

/-- info: 'TDLean.ARC.Derivation.naxis_loses_recolor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.naxis_loses_recolor

/-- info: 'TDLean.ARC.Derivation.size_filter_is_crop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Derivation.size_filter_is_crop

/-- info: 'TDLean.ARC.Components.cellNeighbors_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.cellNeighbors_length

/-- info: 'TDLean.ARC.Components.validNeighbors_le_four' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.validNeighbors_le_four

/-- info: 'TDLean.ARC.Components.bfs_preserves' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.bfs_preserves

/-- info: 'TDLean.ARC.Components.seed_in_component' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.seed_in_component

/-- info: 'TDLean.ARC.Components.componentAt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.componentAt_sound

/-- info: 'TDLean.ARC.Components.componentAt_inBounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.componentAt_inBounds

/-- info: 'TDLean.ARC.Components.allPositions_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.allPositions_length

/-- info: 'TDLean.ARC.Components.components_count_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.components_count_bounded

/-- info: 'TDLean.ARC.Components.nVerdict_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.nVerdict_self

/-- info: 'TDLean.ARC.Components.components_examples' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.components_examples

/-- info: 'TDLean.ARC.Components.ragged_cell_missed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Components.ragged_cell_missed

/-- info: 'TDLean.ARC.ComponentRules.largest_in_components' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.largest_in_components

/-- info: 'TDLean.ARC.ComponentRules.largestComponent_max' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.largestComponent_max

/-- info: 'TDLean.ARC.ComponentRules.smallestComponent_min' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.smallestComponent_min

/-- info: 'TDLean.ARC.ComponentRules.setCell_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.setCell_shape

/-- info: 'TDLean.ARC.ComponentRules.keepLargest_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.keepLargest_shape

/-- info: 'TDLean.ARC.ComponentRules.recolorBySize_shape' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.recolorBySize_shape

/-- info: 'TDLean.ARC.ComponentRules.countToColor_dims' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.countToColor_dims

/-- info: 'TDLean.ARC.ComponentRules.fillBackground_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.fillBackground_zero

/-- info: 'TDLean.ARC.ComponentRules.deriveFunction_recovers_demo' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.deriveFunction_recovers_demo

/-- info: 'TDLean.ARC.ComponentRules.derive_count_to_color_applies' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.derive_count_to_color_applies

/-- info: 'TDLean.ARC.ComponentRules.rule_examples' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.rule_examples

/-- info: 'TDLean.ARC.ComponentRules.count_to_color_not_color' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.ComponentRules.count_to_color_not_color

/-- info: 'TDLean.ARC.Categorical.bind_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_id

/-- info: 'TDLean.ARC.Categorical.inImage_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.inImage_iff

/-- info: 'TDLean.ARC.Categorical.bind_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_comp

/-- info: 'TDLean.ARC.Categorical.bindHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bindHom

/-- info: 'TDLean.ARC.Categorical.bind_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_surjective

/-- info: 'TDLean.ARC.Categorical.bind_not_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_not_injective

/-- info: 'TDLean.ARC.Categorical.transpose_preservesImage' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.transpose_preservesImage

/-- info: 'TDLean.ARC.Categorical.flipH_preservesImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.flipH_preservesImage

/-- info: 'TDLean.ARC.Categorical.flipV_preservesImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.flipV_preservesImage

/-- info: 'TDLean.ARC.Categorical.bind_comp_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_comp_false

/-- info: 'TDLean.ARC.Categorical.bind_flipH_flipV_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bind_flipH_flipV_value

/-- info: 'TDLean.ARC.Categorical.bindSolver_fiberwise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Categorical.bindSolver_fiberwise

/-- info: 'TDLean.ARC.TaskCategory.eval_composeList_append' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.eval_composeList_append

/-- info: 'TDLean.ARC.TaskCategory.nAxis_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.nAxis_nil

/-- info: 'TDLean.ARC.TaskCategory.taskMorphism_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.taskMorphism_nil

/-- info: 'TDLean.ARC.TaskCategory.nAxis_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.nAxis_append

/-- info: 'TDLean.ARC.TaskCategory.taskMorphism_append_of_no_lookup' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.taskMorphism_append_of_no_lookup

/-- info: 'TDLean.ARC.TaskCategory.concat_monoid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.concat_monoid

/-- info: 'TDLean.ARC.TaskCategory.taskCategory_concrete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.taskCategory_concrete

/-- info: 'TDLean.ARC.TaskCategory.taskConcat_concrete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.taskConcat_concrete

/-- info: 'TDLean.ARC.TaskCategory.concat_order_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.concat_order_false

/-- info: 'TDLean.ARC.TaskCategory.taskMorphism_append_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.taskMorphism_append_false

/-- info: 'TDLean.ARC.TaskCategory.nAxis_not_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TaskCategory.nAxis_not_injective

/-- info: 'TDLean.ARC.TwoCategory.taskEquiv_equivalence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.taskEquiv_equivalence

/-- info: 'TDLean.ARC.TwoCategory.two_cell_unit_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.two_cell_unit_assoc

/-- info: 'TDLean.ARC.TwoCategory.taskEquiv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.taskEquiv_iff

/-- info: 'TDLean.ARC.TwoCategory.strict_iff_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.strict_iff_eq

/-- info: 'TDLean.ARC.TwoCategory.strict_implies_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.strict_implies_equiv

/-- info: 'TDLean.ARC.TwoCategory.whisker_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.TwoCategory.whisker_false

/-- info: 'TDLean.ARC.Kleisli.diag_bind_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.diag_bind_eq

/-- info: 'TDLean.ARC.Kleisli.instLawfulMonadDiag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.instLawfulMonadDiag

/-- info: 'TDLean.ARC.Kleisli.lawSolvesB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.lawSolvesB_iff

/-- info: 'TDLean.ARC.Kleisli.kleisliSolver_demos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.kleisliSolver_demos

/-- info: 'TDLean.ARC.Kleisli.kleisliSolver_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.kleisliSolver_first

/-- info: 'TDLean.ARC.Kleisli.kleisliSolver_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.kleisliSolver_nil

/-- info: 'TDLean.ARC.Kleisli.lookupSteps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.lookupSteps_le

/-- info: 'TDLean.ARC.Kleisli.list_option_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.list_option_laws

/-- info: 'TDLean.ARC.Kleisli.fStage_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.fStage_length

/-- info: 'TDLean.ARC.Kleisli.nApply_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.nApply_first

/-- info: 'TDLean.ARC.Kleisli.kleisliSolver_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.kleisliSolver_eq

/-- info: 'TDLean.ARC.Kleisli.kleisliSolver_flip_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.kleisliSolver_flip_false

/-- info: 'TDLean.ARC.Kleisli.dedupAssoc_keeps_last' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.dedupAssoc_keeps_last

/-- info: 'TDLean.ARC.Kleisli.carriers_distinct' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.carriers_distinct

/-- info: 'TDLean.ARC.Kleisli.fLaw_cell_local' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.Kleisli.fLaw_cell_local
