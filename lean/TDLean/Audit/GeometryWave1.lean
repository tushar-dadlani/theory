/-
  TDLean.Audit.GeometryWave1 -- axiom guards for: Geometry -- wave 1 (geometry-metric/).

  Part of the roll-call registered in TDLean.lean (see TDLean/Audit.lean's header); a separate
  module so that adding it does not re-elaborate the existing guards. Every headline sits at tier
  L1 or below (`[propext, Classical.choice, Quot.sound]` or a subset); none uses `sorryAx`.
-/
import TDLean.Geometry.SymbolTables
import TDLean.Geometry.SetMetric
import TDLean.Geometry.Euclid
import TDLean.Geometry.Flow

/-! ### Geometry -- wave 1 (geometry-metric/)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Geometry.SymbolTables.toSign_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.toSign_mul

/-- info: 'TDLean.Geometry.SymbolTables.fieldOp_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.fieldOp_assoc

/-- info: 'TDLean.Geometry.SymbolTables.fieldOp_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.fieldOp_comm

/-- info: 'TDLean.Geometry.SymbolTables.equator_is_attractor_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.equator_is_attractor_false

/-- info: 'TDLean.Geometry.SymbolTables.tensor_step_fixed_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.tensor_step_fixed_iff

/-- info: 'TDLean.Geometry.SymbolTables.A1_self_identity_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.A1_self_identity_false

/-- info: 'TDLean.Geometry.SymbolTables.A1_self_identity_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.A1_self_identity_iff

/-- info: 'TDLean.Geometry.SymbolTables.metricwalk_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.metricwalk_unique

/-- info: 'TDLean.Geometry.SymbolTables.compose_affine_not_composition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.compose_affine_not_composition

/-- info: 'TDLean.Geometry.SymbolTables.apply_compose' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.apply_compose

/-- info: 'TDLean.Geometry.SymbolTables.tower_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.tower_covers

/-- info: 'TDLean.Geometry.SymbolTables.towerChart_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SymbolTables.towerChart_disjoint

/-- info: 'TDLean.Geometry.SetMetric.metricUnit_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.metricUnit_pos

/-- info: 'TDLean.Geometry.SetMetric.field_metric_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.field_metric_sym

/-- info: 'TDLean.Geometry.SetMetric.field_metric_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.field_metric_self

/-- info: 'TDLean.Geometry.SetMetric.field_metric_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.field_metric_triangle

/-- info: 'TDLean.Geometry.SetMetric.fieldMetric_not_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.fieldMetric_not_metric

/-- info: 'TDLean.Geometry.SetMetric.log32_eq_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.log32_eq_logb

/-- info: 'TDLean.Geometry.SetMetric.fieldMetric_eq_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.fieldMetric_eq_dist

/-- info: 'TDLean.Geometry.SetMetric.eq_of_fieldMetric_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.eq_of_fieldMetric_eq_zero

/-- info: 'TDLean.Geometry.SetMetric.fermat_distance_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.fermat_distance_unbounded

/-- info: 'TDLean.Geometry.SetMetric.pythagorean_comma_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.SetMetric.pythagorean_comma_log

/-- info: 'TDLean.Geometry.Euclid.inner_single_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.inner_single_single

/-- info: 'TDLean.Geometry.Euclid.inner_e₀_e₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.inner_e₀_e₁

/-- info: 'TDLean.Geometry.Euclid.inner_e₀_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.inner_e₀_diag

/-- info: 'TDLean.Geometry.Euclid.inner_e₁_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.inner_e₁_diag

/-- info: 'TDLean.Geometry.Euclid.norm_e₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.norm_e₀

/-- info: 'TDLean.Geometry.Euclid.norm_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.norm_diag

/-- info: 'TDLean.Geometry.Euclid.three_rays_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.three_rays_gram

/-- info: 'TDLean.Geometry.Euclid.three_rays_dependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.three_rays_dependent

/-- info: 'TDLean.Geometry.Euclid.bisector_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.bisector_angle

/-- info: 'TDLean.Geometry.Euclid.right_angle_345' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.right_angle_345

/-- info: 'TDLean.Geometry.Euclid.no_smaller_pythagorean_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.no_smaller_pythagorean_triple

/-- info: 'TDLean.Geometry.Euclid.euclid_parametrisation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.euclid_parametrisation

/-- info: 'TDLean.Geometry.Euclid.pythagorean_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.pythagorean_classification

/-- info: 'TDLean.Geometry.Euclid.gap_sq_not_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.gap_sq_not_metric

/-- info: 'TDLean.Geometry.Euclid.square_four_mul_add_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.square_four_mul_add_one_iff

/-- info: 'TDLean.Geometry.Euclid.div_mod_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.div_mod_unique

/-- info: 'TDLean.Geometry.Euclid.line_through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.line_through

/-- info: 'TDLean.Geometry.Euclid.playfair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.playfair

/-- info: 'TDLean.Geometry.Euclid.norm_pole_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.norm_pole_factor

/-- info: 'TDLean.Geometry.Euclid.metricpole_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.metricpole_fixed_iff

/-- info: 'TDLean.Geometry.Euclid.metricpole_orbit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.metricpole_orbit_tendsto

/-- info: 'TDLean.Geometry.Euclid.pointReflection_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Euclid.pointReflection_fixed_iff

/-- info: 'TDLean.Geometry.Flow.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Flow.flow_zero

/-- info: 'TDLean.Geometry.Flow.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Flow.flow_add

/-- info: 'TDLean.Geometry.Flow.hasDerivAt_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Flow.hasDerivAt_flow

/-- info: 'TDLean.Geometry.Flow.flow_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Flow.flow_fixed_iff

/-- info: 'TDLean.Geometry.Flow.flow_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.Flow.flow_tendsto
