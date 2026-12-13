/-
  TDLean.Audit.NumberTheoryCover3 -- axiom guards for TDLean.NumberTheory.CoqCover3
  (Phase 2, unnamed Coq results of number-systems/, part 3).
-/
import TDLean.NumberTheory.CoqCover3

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.N_p_coprime_to_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.N_p_coprime_to_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.N_q_coprime_to_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.N_q_coprime_to_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.N_divisible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.N_divisible

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.mod_mod_divides' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.mod_mod_divides

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.e_p_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.e_p_mod_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.e_p_mod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.e_p_mod_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.e_q_mod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.e_q_mod_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.e_q_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.e_q_mod_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.idempotents_sum_to_one_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.idempotents_sum_to_one_mod_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.idempotents_sum_to_one_mod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.idempotents_sum_to_one_mod_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.idempotents_orthogonal_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.idempotents_orthogonal_mod_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.idempotents_orthogonal_mod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.idempotents_orthogonal_mod_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.reconstruct_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.reconstruct_mod_p

/-- info: 'TDLean.NumberTheory.CoqCover3.Bezout.reconstruct_mod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Bezout.reconstruct_mod_q

/-- info: 'TDLean.NumberTheory.CoqCover3.Cyclomatic.sym3_idempotent_table' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Cyclomatic.sym3_idempotent_table

/-- info: 'TDLean.NumberTheory.CoqCover3.Cyclomatic.crt_decomp_period' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Cyclomatic.crt_decomp_period

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.nat_is_unit_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.nat_is_unit_iff

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.diagonal_points' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.diagonal_points

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.units_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.units_table

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.only_two_units' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.only_two_units

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.units_are_positions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.units_are_positions

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.unit_of_mod6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.unit_of_mod6

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.diagonal_generates_incomparability' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.diagonal_generates_incomparability

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.exp2_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.exp2_pos

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.pow2_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.pow2_mod2

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.fermat_maps_to_diagonal_false' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.fermat_maps_to_diagonal_false

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.fermat_is_unit_false' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.fermat_is_unit_false

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.fermat_permanently_diagonal_false' depends on
axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.fermat_permanently_diagonal_false

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.fermat_maps_to_diagonal_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.fermat_maps_to_diagonal_of_pos

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.fermat_is_unit_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.fermat_is_unit_of_pos

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.tab2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.tab2

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.tab3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.tab3

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.diagonal_closed_under_mul' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.diagonal_closed_under_mul

/-- info: 'TDLean.NumberTheory.CoqCover3.SetField.diagonal_identity' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.SetField.diagonal_identity

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_rotation_invariant_false' does not
depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_rotation_invariant_false

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_symmetric' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_symmetric

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_zero_iff_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.cyclic_dist_zero_iff_equal

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.torus_dist_rotation_invariant_false' does not depend
on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.torus_dist_rotation_invariant_false

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.torus_dist_rotation_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.torus_dist_rotation_invariant

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.torus_dist_symmetric' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.torus_dist_symmetric

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.torus_dist_zero_iff_equal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.torus_dist_zero_iff_equal

/-- info: 'TDLean.NumberTheory.CoqCover3.Metric.METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE_false'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Metric.METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE_false

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.proj_add_of_dvd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.proj_add_of_dvd

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.project_p_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.project_p_add

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.project_q_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.project_q_add

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.project_r_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.project_r_add

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.CRT_decomposes_addition' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.CRT_decomposes_addition

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.prime_dist_translation_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.prime_dist_translation_invariant

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.prime_dist_max_translation_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.prime_dist_max_translation_invariant

/-- info: 'TDLean.NumberTheory.CoqCover3.OneRing.ONE_RING_PRIME_METRIC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.OneRing.ONE_RING_PRIME_METRIC

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.linf_sq_le_l2_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.linf_sq_le_l2_sq

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.l2_sq_le_3_linf_sq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.l2_sq_le_3_linf_sq

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.bounds_tight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.bounds_tight

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.linf_sq_scales' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.linf_sq_scales

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.l2_sq_scales' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.l2_sq_scales

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.bound_is_scale_invariant' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.bound_is_scale_invariant

/-- info: 'TDLean.NumberTheory.CoqCover3.UnitBound.UNIT_INVARIANT_BOUND' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.UnitBound.UNIT_INVARIANT_BOUND

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.kind_info_bit_bounded' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.kind_info_bit_bounded

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.integer_fractional_perpendicular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.integer_fractional_perpendicular

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.integer_fractional_never_collide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.integer_fractional_never_collide

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.dot_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.dot_table

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.tdfloat_decode_perfect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.tdfloat_decode_perfect

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.tdfloat_encoding_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.tdfloat_encoding_injective

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.encode1D_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.encode1D_injective

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.halving_is_info_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.halving_is_info_bit

/-- info: 'TDLean.NumberTheory.CoqCover3.DotEnc.rank_is_tree_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.DotEnc.rank_is_tree_depth

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.unit_midpoint_is_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.unit_midpoint_is_half

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.unit_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.unit_width

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.bisect_halves_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.bisect_halves_width

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.pow2_Q_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.pow2_Q_pos

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.bisect_n_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.bisect_n_width

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.unit_bisection_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.unit_bisection_width

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.binary_search_of_mathematics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.binary_search_of_mathematics

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.bisectN_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.bisectN_dyadic

/-- info: 'TDLean.NumberTheory.CoqCover3.BinSearch.midpoint_is_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.BinSearch.midpoint_is_dyadic

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.Q_addition_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.Q_addition_associative

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.Q_multiplication_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.Q_multiplication_associative

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.Q_addition_commutative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.Q_addition_commutative

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.tdfloat_distributive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.tdfloat_distributive

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.tdfloat_all_groupings_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.tdfloat_all_groupings_equal

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.decimal_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.decimal_sums

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.ieee_add_not_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.ieee_add_not_associative

/-- info: 'TDLean.NumberTheory.CoqCover3.IEEE.ieee_vs_tdfloat_structural_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.IEEE.ieee_vs_tdfloat_structural_difference

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_no_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_no_witness

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_approach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_approach

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.approach_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.approach_vanishing

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_witness_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_witness_exists

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_subset_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_subset_projective

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_extension

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.contradiction_both_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.contradiction_both_hold

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_neq_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_neq_projective

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.agree_except_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.agree_except_vanishing

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_sup_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_sup_attained

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_one_witness_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_one_witness_missing

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_symmetric_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_symmetric_witnesses

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_lub

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_glb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_glb

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.closure_is_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.closure_is_projective

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.unique_vanishing_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.unique_vanishing_point

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.inv_nat_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.inv_nat_parallel

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.affine_parallels_dont_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.affine_parallels_dont_meet

/-- info: 'TDLean.NumberTheory.CoqCover3.Geometry.projective_parallels_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.Geometry.projective_parallels_meet

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.INR_lt_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.INR_lt_1

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.zero_not_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.zero_not_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.one_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.one_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.ge2_not_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.ge2_not_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.nat_in_interval_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.nat_in_interval_iff_one

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.nat_pred_extensionality' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.nat_pred_extensionality

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.nat_pred_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.nat_pred_algebra

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.nat_interval_equiv' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.nat_interval_equiv

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.nat_interval_eq_pred' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.nat_interval_eq_pred

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.interval_predicates_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.interval_predicates_equiv

/-- info: 'TDLean.NumberTheory.CoqCover3.NatInterval.interval_predicates_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover3.NatInterval.interval_predicates_eq
