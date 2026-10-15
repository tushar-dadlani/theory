/-
  TDLean.Audit.SpectralWave42 -- axiom guards for: Spectral theory -- wave 42 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CGammaComplete
import TDLean.Spectral.CLDeriv
import TDLean.Spectral.CLHolo3
import TDLean.Spectral.CTwistEuler341
import TDLean.Spectral.CZetaStripId
import TDLean.Spectral.NewmanCellSum
import TDLean.Spectral.NewmanHolo
import TDLean.Spectral.NewmanTail
import TDLean.Spectral.SelbergD2Reduce
import TDLean.Spectral.XiLnBound
import TDLean.Spectral.XiPeelEntire
import TDLean.Spectral.XiSumBounds
import TDLean.Spectral.XiZeroEnum
import TDLean.Spectral.ZetaNeg15

/-! ### Spectral theory -- wave 42 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CGammaComplete.FE_diff_zero_halfplane' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGammaComplete.FE_diff_zero_halfplane

/-- info: 'TDLean.Spectral.CGammaComplete.GammaC_FE_complete' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGammaComplete.GammaC_FE_complete

/-- info: 'TDLean.Spectral.CGammaComplete.GammaC_functional_equation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGammaComplete.GammaC_functional_equation

/-- info: 'TDLean.Spectral.CGammaComplete.GammaC_FE_iff_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGammaComplete.GammaC_FE_iff_Gamma

/-- info: 'TDLean.Spectral.CLDeriv.LFun_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLDeriv.LFun_deriv

/-- info: 'TDLean.Spectral.CLDeriv.Lterm_second_order' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLDeriv.Lterm_second_order

/-- info: 'TDLean.Spectral.CLDeriv.bl2_sum_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLDeriv.bl2_sum_cv

/-- info: 'TDLean.Spectral.CLDeriv.Ldterm_series_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLDeriv.Ldterm_series_deriv

/-- info: 'TDLean.Spectral.CLDeriv.hasSum_neg_deriv_LFun' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLDeriv.hasSum_neg_deriv_LFun

/-- info: 'TDLean.Spectral.CLHolo3.LFun_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo3.LFun_holo

/-- info: 'TDLean.Spectral.CLHolo3.LFun_holo_at' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo3.LFun_holo_at

/-- info: 'TDLean.Spectral.CLHolo3.gwL_holo0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo3.gwL_holo0

/-- info: 'TDLean.Spectral.CLHolo3.unifL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo3.unifL

/-- info: 'TDLean.Spectral.CLHolo3.LFun_analyticOnNhd'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo3.LFun_analyticOnNhd'

/-- info: 'TDLean.Spectral.ZetaNeg15.zeta_ext_neg15' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg15.zeta_ext_neg15

/-- info: 'TDLean.Spectral.ZetaNeg15.zeta_neg15' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg15.zeta_neg15

/-- info: 'TDLean.Spectral.ZetaNeg15.zetaFE_neg15' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg15.zetaFE_neg15

/-- info: 'TDLean.Spectral.ZetaNeg15.zeta_ext_neg15_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg15.zeta_ext_neg15_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg15.GamH_neg_15half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg15.GamH_neg_15half_Gamma

/-- info: 'TDLean.Spectral.CTwistEuler341.tfo_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistEuler341.tfo_L

/-- info: 'TDLean.Spectral.CTwistEuler341.tfo_LC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistEuler341.tfo_LC

/-- info: 'TDLean.Spectral.CTwistEuler341.tfo_dirichletCharacter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistEuler341.tfo_dirichletCharacter

/-- info: 'TDLean.Spectral.CTwistEuler341.tQ_factor_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistEuler341.tQ_factor_pos

/-- info: 'TDLean.Spectral.CZetaStripId.XiC_completed_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaStripId.XiC_completed_strip

/-- info: 'TDLean.Spectral.CZetaStripId.XiC_zero_iff_zetaC_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaStripId.XiC_zero_iff_zetaC_zero

/-- info: 'TDLean.Spectral.CZetaStripId.xi_eq_Breg_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaStripId.xi_eq_Breg_strip

/-- info: 'TDLean.Spectral.CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero

/-- info: 'TDLean.Spectral.NewmanCellSum.LTN_cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanCellSum.LTN_cell

/-- info: 'TDLean.Spectral.NewmanCellSum.LTN_stepsum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanCellSum.LTN_stepsum

/-- info: 'TDLean.Spectral.NewmanCellSum.stepsum_eq_gT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanCellSum.stepsum_eq_gT

/-- info: 'TDLean.Spectral.NewmanHolo.LTN_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanHolo.LTN_holo

/-- info: 'TDLean.Spectral.NewmanHolo.NK_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanHolo.NK_eq

/-- info: 'TDLean.Spectral.NewmanHolo.LTN'_eq_gT'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanHolo.LTN'_eq_gT'

/-- info: 'TDLean.Spectral.NewmanHolo.LTN_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanHolo.LTN_differentiable

/-- info: 'TDLean.Spectral.NewmanTail.LTN_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTail.LTN_tail

/-- info: 'TDLean.Spectral.NewmanTail.LTN_tail_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTail.LTN_tail_le

/-- info: 'TDLean.Spectral.NewmanTail.gN_Re_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTail.gN_Re_cv

/-- info: 'TDLean.Spectral.NewmanTail.gN_eq_gNewman' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTail.gN_eq_gNewman

/-- info: 'TDLean.Spectral.NewmanTail.gN_tail_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTail.gN_tail_sharp

/-- info: 'TDLean.Spectral.SelbergD2Reduce.D2_le_Wc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergD2Reduce.D2_le_Wc

/-- info: 'TDLean.Spectral.SelbergD2Reduce.D2_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergD2Reduce.D2_tendsto

/-- info: 'TDLean.Spectral.SelbergD2Reduce.Wc_not_littleo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergD2Reduce.Wc_not_littleo

/-- info: 'TDLean.Spectral.XiLnBound.xi_ln_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLnBound.xi_ln_bound

/-- info: 'TDLean.Spectral.XiLnBound.XiM_ln_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLnBound.XiM_ln_bound

/-- info: 'TDLean.Spectral.XiLnBound.XiM_neg3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLnBound.XiM_neg3

/-- info: 'TDLean.Spectral.XiLnBound.xi_ln_bound_tlogt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLnBound.xi_ln_bound_tlogt

/-- info: 'TDLean.Spectral.XiPeelEntire.xi_XiPeel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelEntire.xi_XiPeel

/-- info: 'TDLean.Spectral.XiPeelEntire.xi_disk_invsq_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelEntire.xi_disk_invsq_uncond

/-- info: 'TDLean.Spectral.XiPeelEntire.peel_subperm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelEntire.peel_subperm

/-- info: 'TDLean.Spectral.XiPeelEntire.xi_peel_directed_mult' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelEntire.xi_peel_directed_mult

/-- info: 'TDLean.Spectral.XiSumBounds.xi_sum_inv1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSumBounds.xi_sum_inv1

/-- info: 'TDLean.Spectral.XiSumBounds.xi_sum_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSumBounds.xi_sum_tail

/-- info: 'TDLean.Spectral.XiSumBounds.xi_finset_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSumBounds.xi_finset_tail

/-- info: 'TDLean.Spectral.XiSumBounds.xi_tsum_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiSumBounds.xi_tsum_tail

/-- info: 'TDLean.Spectral.XiZeroEnum.enum_is_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroEnum.enum_is_zero

/-- info: 'TDLean.Spectral.XiZeroEnum.enum_sum_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroEnum.enum_sum_bound

/-- info: 'TDLean.Spectral.XiZeroEnum.zeroEnum_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroEnum.zeroEnum_exists

/-- info: 'TDLean.Spectral.XiZeroEnum.ZeroEnum.summable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroEnum.ZeroEnum.summable

/-- info: 'TDLean.Spectral.XiZeroEnum.ZeroEnum.range_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroEnum.ZeroEnum.range_eq

