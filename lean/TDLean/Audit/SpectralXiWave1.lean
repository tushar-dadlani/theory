/-
  TDLean.Audit.SpectralXiWave1 -- axiom guards for the Spectral Xi wave (group B):
  Hadamard factorisation and zero counting for `XiC` (16 files of `spectral-theory/`,
  LEDGER §3.14b). Tier: `[propext, Classical.choice, Quot.sound]`, the tier of every
  neighbouring `Spectral.Xi*` module.
-/
import TDLean.Spectral.XiCountData
import TDLean.Spectral.XiEnumOnto
import TDLean.Spectral.XiGreedyEnum
import TDLean.Spectral.XiHDiskBound
import TDLean.Spectral.XiHadamardGlue
import TDLean.Spectral.XiHadamardOrderOne
import TDLean.Spectral.XiHadamardUncond
import TDLean.Spectral.XiJumpRadius
import TDLean.Spectral.XiLexCount
import TDLean.Spectral.XiLogDerivUncond
import TDLean.Spectral.XiLogDerivZeros
import TDLean.Spectral.XiMultTransfer
import TDLean.Spectral.XiMultiplicity
import TDLean.Spectral.XiPeelBuild
import TDLean.Spectral.XiPeelExtend
import TDLean.Spectral.XiSubQuadLog

/-! ### Spectral Xi wave 1 -- whitespace-lax guards -/

/-- info: 'TDLean.Spectral.XiCountData.Ncount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_spec

/-- info: 'TDLean.Spectral.XiCountData.Ncount_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_max

/-- info: 'TDLean.Spectral.XiCountData.Ncount_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_mono

/-- info: 'TDLean.Spectral.XiCountData.Ncount_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_jump

/-- info: 'TDLean.Spectral.XiCountData.Ncount_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_unbounded

/-- info: 'TDLean.Spectral.XiCountData.Ncount_27_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_27_ge_6

/-- info: 'TDLean.Spectral.XiMultiplicity.Mult_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultiplicity.Mult_spec

/-- info: 'TDLean.Spectral.XiMultiplicity.Mult_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultiplicity.Mult_max

/-- info: 'TDLean.Spectral.XiMultiplicity.Mult_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultiplicity.Mult_pos_iff

/-- info: 'TDLean.Spectral.XiMultiplicity.Mult_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultiplicity.Mult_count

/-- info: 'TDLean.Spectral.XiMultiplicity.Mult_eq_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultiplicity.Mult_eq_order

/-- info: 'TDLean.Spectral.XiPeelBuild.peel_one_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelBuild.peel_one_more

/-- info: 'TDLean.Spectral.XiPeelBuild.distinct_zeros_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelBuild.distinct_zeros_peel

/-- info: 'TDLean.Spectral.XiPeelBuild.MultTransfers_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelBuild.MultTransfers_at_one

/-- info: 'TDLean.Spectral.XiMultTransfer.peel_step_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultTransfer.peel_step_vanishes

/-- info: 'TDLean.Spectral.XiMultTransfer.MultTransfers_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultTransfer.MultTransfers_holds

/-- info: 'TDLean.Spectral.XiMultTransfer.peel_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiMultTransfer.peel_block

/-- info: 'TDLean.Spectral.XiPeelExtend.peel_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelExtend.peel_add_one

/-- info: 'TDLean.Spectral.XiPeelExtend.sub_mult_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelExtend.sub_mult_peel

/-- info: 'TDLean.Spectral.XiPeelExtend.peel_iff_sub_mult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelExtend.peel_iff_sub_mult

/-- info: 'TDLean.Spectral.XiPeelExtend.ZeroEnum_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelExtend.ZeroEnum_of_spec

/-- info: 'TDLean.Spectral.XiLexCount.Nlex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLexCount.Nlex_spec

/-- info: 'TDLean.Spectral.XiLexCount.Nlex_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLexCount.Nlex_jump

/-- info: 'TDLean.Spectral.XiLexCount.lex_jump_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLexCount.lex_jump_attained

/-- info: 'TDLean.Spectral.XiLexCount.zero_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLexCount.zero_determined

/-- info: 'TDLean.Spectral.XiJumpRadius.jump_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiJumpRadius.jump_attained

/-- info: 'TDLean.Spectral.XiJumpRadius.rjump_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiJumpRadius.rjump_attained

/-- info: 'TDLean.Spectral.XiJumpRadius.rjump_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiJumpRadius.rjump_mono

/-- info: 'TDLean.Spectral.XiJumpRadius.Ncount_rjump_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiJumpRadius.Ncount_rjump_le

/-- info: 'TDLean.Spectral.XiGreedyEnum.grho_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGreedyEnum.grho_mono

/-- info: 'TDLean.Spectral.XiGreedyEnum.cond_iii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGreedyEnum.cond_iii

/-- info: 'TDLean.Spectral.XiGreedyEnum.cond_iv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGreedyEnum.cond_iv

/-- info: 'TDLean.Spectral.XiGreedyEnum.xi_zero_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGreedyEnum.xi_zero_enum

/-- info: 'TDLean.Spectral.XiGreedyEnum.xi_zero_enumG_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGreedyEnum.xi_zero_enumG_exists

/-- info: 'TDLean.Spectral.XiEnumOnto.grho_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiEnumOnto.grho_onto

/-- info: 'TDLean.Spectral.XiEnumOnto.RH_iff_WeilPositive_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiEnumOnto.RH_iff_WeilPositive_enum

/-- info: 'TDLean.Spectral.XiEnumOnto.WeilPositive_iff_no_left_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiEnumOnto.WeilPositive_iff_no_left_enum

/-- info: 'TDLean.Spectral.XiEnumOnto.grho_lists_a_certified_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiEnumOnto.grho_lists_a_certified_zero

/-- info: 'TDLean.Spectral.XiHadamardGlue.Hglob_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardGlue.Hglob_holo

/-- info: 'TDLean.Spectral.XiHadamardGlue.Hglob_ne0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardGlue.Hglob_ne0

/-- info: 'TDLean.Spectral.XiHadamardGlue.Hglob_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardGlue.Hglob_id

/-- info: 'TDLean.Spectral.XiHadamardGlue.xi_hadamard_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardGlue.xi_hadamard_global

/-- info: 'TDLean.Spectral.XiHadamardGlue.Hglob_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardGlue.Hglob_eq_exp

/-- info: 'TDLean.Spectral.XiHDiskBound.xi_H_disk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHDiskBound.xi_H_disk_bound

/-- info: 'TDLean.Spectral.XiHadamardOrderOne.xi_hadamard_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardOrderOne.xi_hadamard_factor

/-- info: 'TDLean.Spectral.XiSubQuadLog.Mf_subquad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSubQuadLog.Mf_subquad

/-- info: 'TDLean.Spectral.XiSubQuadLog.Mf_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSubQuadLog.Mf_dominates

/-- info: 'TDLean.Spectral.XiSubQuadLog.xi_subquadlog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSubQuadLog.xi_subquadlog

/-- info: 'TDLean.Spectral.XiSubQuadLog.xi_hadamard_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSubQuadLog.xi_hadamard_final

/-- info: 'TDLean.Spectral.XiHadamardUncond.enumG_Hlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUncond.enumG_Hlow

/-- info: 'TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional

/-- info: 'TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_strong

/-- info: 'TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_FE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_FE

/-- info: 'TDLean.Spectral.XiLogDerivZeros.Tdev_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivZeros.Tdev_le

/-- info: 'TDLean.Spectral.XiLogDerivZeros.Td_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivZeros.Td_bound

/-- info: 'TDLean.Spectral.XiLogDerivZeros.Pinf_logderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivZeros.Pinf_logderiv

/-- info: 'TDLean.Spectral.XiLogDerivZeros.xi_logderiv_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivZeros.xi_logderiv_zeros

/-- info: 'TDLean.Spectral.XiLogDerivUncond.xi_logderiv_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivUncond.xi_logderiv_uncond

/-- info: 'TDLean.Spectral.XiLogDerivUncond.xi_logderiv_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLogDerivUncond.xi_logderiv_const
