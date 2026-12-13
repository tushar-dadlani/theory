/-
  TDLean.Audit.GeometryCover3 -- axiom guards for TDLean.Geometry.CoqCover3
  (unnamed geometry-metric results, phase 2). Tier L1 or below
  (propext, Classical.choice, Quot.sound).
-/
import TDLean.Geometry.CoqCover3

/-- info: 'TDLean.Geometry.CoqCover3.PT.pythagorean_triangle_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.PT.pythagorean_triangle_table

/-- info: 'TDLean.Geometry.CoqCover3.ID.phase_gap_is_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.phase_gap_is_one

/-- info: 'TDLean.Geometry.CoqCover3.ID.phase_gap_sq_is_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.phase_gap_sq_is_one

/-- info: 'TDLean.Geometry.CoqCover3.ID.gap_sq_symmetric' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.gap_sq_symmetric

/-- info: 'TDLean.Geometry.CoqCover3.ID.gap_sq_zero_iff_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.gap_sq_zero_iff_equal

/-- info: 'TDLean.Geometry.CoqCover3.ID.diffSq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diffSq_eq

/-- info: 'TDLean.Geometry.CoqCover3.ID.diff_sq_base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diff_sq_base

/-- info: 'TDLean.Geometry.CoqCover3.ID.diff_sq_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diff_sq_odd

/-- info: 'TDLean.Geometry.CoqCover3.ID.diff_sq_perfect_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diff_sq_perfect_iff

/-- info: 'TDLean.Geometry.CoqCover3.ID.diff_sq_0_perfect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diff_sq_0_perfect

/-- info: 'TDLean.Geometry.CoqCover3.ID.diff_sq_2_perfect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.diff_sq_2_perfect

/-- info: 'TDLean.Geometry.CoqCover3.ID.recover_diffSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.recover_diffSq

/-- info: 'TDLean.Geometry.CoqCover3.ID.full_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.full_recovery

/-- info: 'TDLean.Geometry.CoqCover3.ID.gap_sq_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.gap_sq_lossless

/-- info: 'TDLean.Geometry.CoqCover3.ID.pythag_sum_formula' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.pythag_sum_formula

/-- info: 'TDLean.Geometry.CoqCover3.ID.inv_pythag_eq_diff_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.inv_pythag_eq_diff_sq

/-- info: 'TDLean.Geometry.CoqCover3.ID.inverse_pythag_recovers_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.inverse_pythag_recovers_i

/-- info: 'TDLean.Geometry.CoqCover3.ID.inverse_distance_closes_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.inverse_distance_closes_tower

/-- info: 'TDLean.Geometry.CoqCover3.ID.equidistant_from_diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.equidistant_from_diagonal

/-- info: 'TDLean.Geometry.CoqCover3.ID.INVERSE_DISTANCE_CLOSES_PVSNP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover3.ID.INVERSE_DISTANCE_CLOSES_PVSNP
