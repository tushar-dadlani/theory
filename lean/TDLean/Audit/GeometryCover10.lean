/-
  TDLean.Audit.GeometryCover10 -- axiom guards for TDLean.Geometry.CoqCover10
  (unnamed geometry-metric results, phase 2). Tier L1 or below
  (propext, Classical.choice, Quot.sound).
-/
import TDLean.Geometry.CoqCover10

/-- info: 'TDLean.Geometry.CoqCover10.TR.three_rays_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.TR.three_rays_table

/-- info: 'TDLean.Geometry.CoqCover10.metricwalk_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.metricwalk_table

/-- info: 'TDLean.Geometry.CoqCover10.HS.tower_limit_is_hilbert_complete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.HS.tower_limit_is_hilbert_complete

/-- info: 'TDLean.Geometry.CoqCover10.HS.dirac_step_absorbs_null_space' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.HS.dirac_step_absorbs_null_space

/-- info: 'TDLean.Geometry.CoqCover10.HS.spectral_gap_is_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.HS.spectral_gap_is_one

/-- info: 'TDLean.Geometry.CoqCover10.HS.domain_minus_kernel_is_basis' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.HS.domain_minus_kernel_is_basis

/-- info: 'TDLean.Geometry.CoqCover10.HS.ML_IS_HILBERT_COMPLETION' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.HS.ML_IS_HILBERT_COMPLETION

/-- info: 'TDLean.Geometry.CoqCover10.FL.tower_depth_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.FL.tower_depth_increasing

/-- info: 'TDLean.Geometry.CoqCover10.FL.tower_below_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.FL.tower_below_disc

/-- info: 'TDLean.Geometry.CoqCover10.FL.hopf_vf_vanishes_at_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.FL.hopf_vf_vanishes_at_fixed_point

/-- info: 'TDLean.Geometry.CoqCover10.FL.hopf_vf_positive_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.FL.hopf_vf_positive_below

/-- info: 'TDLean.Geometry.CoqCover10.ZN.observer_disjoint_cause' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.ZN.observer_disjoint_cause

/-- info: 'TDLean.Geometry.CoqCover10.ZN.observer_disjoint_effect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.ZN.observer_disjoint_effect

/-- info: 'TDLean.Geometry.CoqCover10.GR.color_eqb_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.GR.color_eqb_refl

/-- info: 'TDLean.Geometry.CoqCover10.GR.color_eqb_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover10.GR.color_eqb_eq
