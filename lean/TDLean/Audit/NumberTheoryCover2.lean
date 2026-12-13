/-
  TDLean.Audit.NumberTheoryCover2 -- axiom guards for TDLean.NumberTheory.CoqCover2
  (phase 2: unnamed results of number-systems/{arithmetic_field_conjecture, NaturalField,
  div_mod_field, QInterval, RInterval, LinAlgInterval}.v).
-/
import TDLean.NumberTheory.CoqCover2

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.mod_multiple' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.mod_multiple

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.vacuum_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.vacuum_total

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.vacuum_exclusive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.vacuum_exclusive

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.square_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.square_mod4

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.squares_in_vacuum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.squares_in_vacuum

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.two_self_annihilates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.two_self_annihilates

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.attractor_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.attractor_total

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.attractor_no_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.attractor_no_inverse

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.attractor_has_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.attractor_has_inv

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_bool_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_bool_spec

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.mod12_mod3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.mod12_mod3

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.mod12_mod4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.mod12_mod4

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.field_factorizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.field_factorizes

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_small_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_small_fwd

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_small_bwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_small_bwd

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_iff_mod12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_iff_mod12

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.V1_mul_V1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.V1_mul_V1

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.V3_mul_V3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.V3_mul_V3

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.V1_mul_V3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.V1_mul_V3

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.mod3_integral_domain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.mod3_integral_domain

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_mul_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_mul_closed

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_even

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_div3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_div3

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_odd

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_A0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.prime_gt3_not_A0

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.AFC_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.AFC_I

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.product_of_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.product_of_primes

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.two_not_stable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.two_not_stable

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.three_not_stable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.three_not_stable

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_no_even_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_no_even_factor

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_no_3_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_no_3_factor

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_pow

/-- info: 'TDLean.NumberTheory.CoqCover2.AFC.stable_prime_factor_gt3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.AFC.stable_prime_factor_gt3

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.mod2_period2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.mod2_period2

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.mod3_period3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.mod3_period3

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.mod1_fixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.mod1_fixed

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_period6_mod2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_period6_mod2

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_period6_mod3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_period6_mod3

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.period6_full' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.period6_full

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.origin_not_on_diagonal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.origin_not_on_diagonal

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.pos1_on_diagonal_A' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.pos1_on_diagonal_A

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.pos5_on_diagonal_B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.pos5_on_diagonal_B

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.pos2_not_on_diagonal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.pos2_not_on_diagonal

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.pos3_not_on_diagonal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.pos3_not_on_diagonal

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.pos4_not_on_diagonal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.pos4_not_on_diagonal

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.diagonals_exclusive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.diagonals_exclusive

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_dist_refl_mod2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_dist_refl_mod2

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_dist_refl_mod3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_dist_refl_mod3

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_dist_sym_mod2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_dist_sym_mod2

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_dist_sym_mod3_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_dist_sym_mod3_zero

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.dist_zero_mod2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.dist_zero_mod2

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.dist_zero_mod3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.dist_zero_mod3

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_succ_preserves_mod1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_succ_preserves_mod1

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.natField_origin_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.natField_origin_table

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.field_origin_is_origin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.field_origin_is_origin

/-- info: 'TDLean.NumberTheory.CoqCover2.NatField.origin_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.NatField.origin_unique

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.div_mod_checks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.div_mod_checks

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.period_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.period_check

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.mod_lives_on_mod3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.mod_lives_on_mod3

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.att_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.att_stable

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.div_gen_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.div_gen_finite

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.div_lives_on_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.div_lives_on_mod2

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.gen_maps_to_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.gen_maps_to_div

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.diagonal_encodes_div_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.diagonal_encodes_div_mod

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.mod3_period6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.mod3_period6

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.mod_lives_on_mod9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.mod_lives_on_mod9

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.div_lives_on_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.div_lives_on_mod8

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.diagonal72_encodes_div_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.diagonal72_encodes_div_mod

/-- info: 'TDLean.NumberTheory.CoqCover2.DivMod.div_mod_field_theorem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.DivMod.div_mod_field_theorem

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_interval_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_interval_table

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_between

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_pos

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_le_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.Q_midpoint_le_1

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_density

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_pred_extensionality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_pred_extensionality

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_inter_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_inter_idempotent

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_union_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_union_idempotent

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_inter_full_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_inter_full_r

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_union_empty_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_union_empty_r

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_inter_empty_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_inter_empty_r

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_union_full_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_union_full_r

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_union_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_union_complement

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_inter_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_inter_complement

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_inter_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_inter_comm

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_union_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_union_comm

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_interval_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_interval_equiv

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_interval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_interval_eq

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.Q2R_01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.Q2R_01

/-- info: 'TDLean.NumberTheory.CoqCover2.QInt.q_real_interval_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.QInt.q_real_interval_agree

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.in_interval_conj_iff_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.in_interval_conj_iff_alt

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_pred_extensionality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_pred_extensionality

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_predicates_eq_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_predicates_eq_derived

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_by_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_by_1

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_subset_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_subset_bound

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_completeness

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_sup_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_sup_positive

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_sup_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_sup_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_dense_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_dense_R

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.Q_dense_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.Q_dense_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_inter_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_inter_idempotent

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_union_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_union_idempotent

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_inter_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_inter_full

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_union_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_union_empty

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_inter_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_inter_empty

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_union_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_union_full

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_union_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_union_complement

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_inter_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_inter_complement

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_inter_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_inter_comm

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.r_union_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.r_union_comm

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.nat_R_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.nat_R_interval

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.inv_nat_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.inv_nat_in_interval

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.inv_naturals_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.inv_naturals_upper_bound

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.inv_naturals_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.inv_naturals_lub

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.axiom_is_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.axiom_is_theorem

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.vs_axioms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.vs_axioms

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_sup_is_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_sup_is_1

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_bounded_below

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_bounded

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.witness_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.witness_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.witness_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.witness_below

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.inf_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.inf_witness

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_inf_is_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_inf_is_0

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.inf_not_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.inf_not_attained

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.scaled_bounded_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.scaled_bounded_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.scaled_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.scaled_sup

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.scaled_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.scaled_bounded

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.scaled_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.scaled_zero

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.scaled_neg_bounded_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.scaled_neg_bounded_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.translated_bounded_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.translated_bounded_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.translated_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.translated_sup

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.affine_bounded_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.affine_bounded_above

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.affine_sup_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.affine_sup_positive

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_convex

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.convex_subset_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.convex_subset_bounded

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.bounded_above_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.bounded_above_ext

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.both_intervals_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.both_intervals_bounded

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.boundedness_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.boundedness_invariant

/-- info: 'TDLean.NumberTheory.CoqCover2.RInt.interval_alt_bounded_via_extensionality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover2.RInt.interval_alt_bounded_via_extensionality
