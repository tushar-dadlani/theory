/-
  TDLean.Audit.NumberTheoryCover1 -- axiom guards for TDLean.NumberTheory.CoqCover1
  (unnamed results of number-systems/{BitwiseArbitraryInt,BigIntArith,NaturalNumbersPyramid}.v).
  Tier: choice-free (no Classical.choice); several declarations use no axiom at all.
-/
import TDLean.NumberTheory.CoqCover1

/-- info: 'TDLean.NumberTheory.CoqCover1.triadicOp_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.triadicOp_table

/-- info: 'TDLean.NumberTheory.CoqCover1.triadicOp_toInt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.triadicOp_toInt

/-- info: 'TDLean.NumberTheory.CoqCover1.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.encode_decode

/-- info: 'TDLean.NumberTheory.CoqCover1.bitPosition_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitPosition_decode

/-- info: 'TDLean.NumberTheory.CoqCover1.beyond_bit_length_is_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.beyond_bit_length_is_zero

/-- info: 'TDLean.NumberTheory.CoqCover1.orBits_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.orBits_laws

/-- info: 'TDLean.NumberTheory.CoqCover1.andBits_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.andBits_laws

/-- info: 'TDLean.NumberTheory.CoqCover1.xorBits_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.xorBits_laws

/-- info: 'TDLean.NumberTheory.CoqCover1.shl_shr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.shl_shr

/-- info: 'TDLean.NumberTheory.CoqCover1.bitsToNat_prependZeros' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitsToNat_prependZeros

/-- info: 'TDLean.NumberTheory.CoqCover1.bv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bv_le

/-- info: 'TDLean.NumberTheory.CoqCover1.fullAdder_correct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.fullAdder_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.bitsToNat_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitsToNat_cons

/-- info: 'TDLean.NumberTheory.CoqCover1.addCarryBits_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.addCarryBits_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.addBits_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.addBits_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.bigAddPos_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bigAddPos_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.bitsNot_involutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitsNot_involutive

/-- info: 'TDLean.NumberTheory.CoqCover1.bitsToNat_not_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitsToNat_not_add

/-- info: 'TDLean.NumberTheory.CoqCover1.twos_complement_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.twos_complement_value

/-- info: 'TDLean.NumberTheory.CoqCover1.subBitsNat_one_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.subBitsNat_one_zero

/-- info: 'TDLean.NumberTheory.CoqCover1.add_not_add_carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.add_not_add_carry

/-- info: 'TDLean.NumberTheory.CoqCover1.add_twosComplement_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.add_twosComplement_self

/-- info: 'TDLean.NumberTheory.CoqCover1.bitsToNat_replicate_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bitsToNat_replicate_false

/-- info: 'TDLean.NumberTheory.CoqCover1.sub_self_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sub_self_zero

/-- info: 'TDLean.NumberTheory.CoqCover1.sub_semantic_self_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sub_semantic_self_zero

/-- info: 'TDLean.NumberTheory.CoqCover1.sub_is_add_twos_complement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sub_is_add_twos_complement

/-- info: 'TDLean.NumberTheory.CoqCover1.sub_bits_via_twos_complement_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sub_bits_via_twos_complement_false

/-- info: 'TDLean.NumberTheory.CoqCover1.sub_uses_n_strand_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sub_uses_n_strand_false

/-- info: 'TDLean.NumberTheory.CoqCover1.spec_sub_twos_complement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.spec_sub_twos_complement

/-- info: 'TDLean.NumberTheory.CoqCover1.borrow_is_n_strand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.borrow_is_n_strand

/-- info: 'TDLean.NumberTheory.CoqCover1.compare_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.compare_refl

/-- info: 'TDLean.NumberTheory.CoqCover1.compareBits_not_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.compareBits_not_value

/-- info: 'TDLean.NumberTheory.CoqCover1.parity_is_info_bit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.parity_is_info_bit

/-- info: 'TDLean.NumberTheory.CoqCover1.mulAux_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.mulAux_value

/-- info: 'TDLean.NumberTheory.CoqCover1.bigMulPos_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bigMulPos_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.trim_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.trim_value

/-- info: 'TDLean.NumberTheory.CoqCover1.div_step_remainder_bound_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.div_step_remainder_bound_false

/-- info: 'TDLean.NumberTheory.CoqCover1.euclidean_division' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.euclidean_division

/-- info: 'TDLean.NumberTheory.CoqCover1.spec_sub_add_inverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.spec_sub_add_inverse

/-- info: 'TDLean.NumberTheory.CoqCover1.spec_mod_add_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.spec_mod_add_mul

/-- info: 'TDLean.NumberTheory.CoqCover1.mod_small_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.mod_small_cases

/-- info: 'TDLean.NumberTheory.CoqCover1.bits_mod2_is_lsb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.bits_mod2_is_lsb

/-- info: 'TDLean.NumberTheory.CoqCover1.spectral_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.spectral_crt

/-- info: 'TDLean.NumberTheory.CoqCover1.div2_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.div2_correct

/-- info: 'TDLean.NumberTheory.CoqCover1.mod_two_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.mod_two_mul

/-- info: 'TDLean.NumberTheory.CoqCover1.divk2_remainder_is_low_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.divk2_remainder_is_low_bits

/-- info: 'TDLean.NumberTheory.CoqCover1.pyramid_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.pyramid_table

/-- info: 'TDLean.NumberTheory.CoqCover1.cellOf_not_injective_mod6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.cellOf_not_injective_mod6

/-- info: 'TDLean.NumberTheory.CoqCover1.symOf_classes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.symOf_classes

/-- info: 'TDLean.NumberTheory.CoqCover1.symOf_cells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.symOf_cells

/-- info: 'TDLean.NumberTheory.CoqCover1.sym_period_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.sym_period_6

/-- info: 'TDLean.NumberTheory.CoqCover1.ten_naturals_pyramid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CoqCover1.ten_naturals_pyramid
