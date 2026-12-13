/-
  TDLean.Audit.GeometryCover7 -- axiom guards for TDLean.Geometry.CoqCover7
  (unnamed geometry-metric results, phase 2). Tier L1 or below
  (propext, Classical.choice, Quot.sound).
-/
import TDLean.Geometry.CoqCover7

/-- info: 'TDLean.Geometry.CoqCover7.PS.step_sub_unit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.step_sub_unit

/-- info: 'TDLean.Geometry.CoqCover7.PS.norm_symmetric' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.norm_symmetric

/-- info: 'TDLean.Geometry.CoqCover7.PS.hypotenuse_uniquely_determined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.hypotenuse_uniquely_determined

/-- info: 'TDLean.Geometry.CoqCover7.PS.pyth_c_is_gauss_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.pyth_c_is_gauss_norm

/-- info: 'TDLean.Geometry.CoqCover7.PS.thirteen_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.thirteen_irreducible

/-- info: 'TDLean.Geometry.CoqCover7.PS.infer_all_from_two_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.infer_all_from_two_counts

/-- info: 'TDLean.Geometry.CoqCover7.PS.symbol_lengths_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.PS.symbol_lengths_table

/-- info: 'TDLean.Geometry.CoqCover7.EQ.diagonals_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.diagonals_orthogonal

/-- info: 'TDLean.Geometry.CoqCover7.EQ.diagonals_meet_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.diagonals_meet_at_origin

/-- info: 'TDLean.Geometry.CoqCover7.EQ.phase_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.phase_table

/-- info: 'TDLean.Geometry.CoqCover7.EQ.FS_on_equator_is_one_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.FS_on_equator_is_one_quarter

/-- info: 'TDLean.Geometry.CoqCover7.EQ.square_semiprime_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.square_semiprime_coord

/-- info: 'TDLean.Geometry.CoqCover7.EQ.square_semiprimes_on_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.square_semiprimes_on_equator

/-- info: 'TDLean.Geometry.CoqCover7.EQ.FS_at_square_semiprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.FS_at_square_semiprime

/-- info: 'TDLean.Geometry.CoqCover7.EQ.square_semiprime_height_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.square_semiprime_height_zero

/-- info: 'TDLean.Geometry.CoqCover7.EQ.general_semiprime_between_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.general_semiprime_between_poles

/-- info: 'TDLean.Geometry.CoqCover7.EQ.EQUATOR_GEOMETRY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover7.EQ.EQUATOR_GEOMETRY
