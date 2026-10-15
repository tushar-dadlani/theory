/-
  TDLean.Audit.SpectralWave41 -- axiom guards for: Spectral theory -- wave 41 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CFEChain
import TDLean.Spectral.CLHolo2
import TDLean.Spectral.CTwist341
import TDLean.Spectral.CZetaXiComplex
import TDLean.Spectral.GammaExpLog
import TDLean.Spectral.NewmanTransform
import TDLean.Spectral.SelbergDlogControl
import TDLean.Spectral.SelbergLambda2Dip
import TDLean.Spectral.SelbergStarSigned
import TDLean.Spectral.XiFiniteFactor
import TDLean.Spectral.XiGoodRadius
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.ZetaNeg13

/-! ### Spectral theory -- wave 41 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CFEChain.FE_diff_ptcont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChain.FE_diff_ptcont

/-- info: 'TDLean.Spectral.CFEChain.FE_diff_continuousOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChain.FE_diff_continuousOn

/-- info: 'TDLean.Spectral.CFEChain.FE_diff_analyticOnNhd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChain.FE_diff_analyticOnNhd

/-- info: 'TDLean.Spectral.CFEChain.FE_diff_eqOn_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChain.FE_diff_eqOn_zero

/-- info: 'TDLean.Spectral.CLHolo2.L_unif_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo2.L_unif_tail

/-- info: 'TDLean.Spectral.CLHolo2.Ebound_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo2.Ebound_cv0

/-- info: 'TDLean.Spectral.CLHolo2.L_tendstoUniformlyOn_box' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo2.L_tendstoUniformlyOn_box

/-- info: 'TDLean.Spectral.CLHolo2.LFun_differentiableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo2.LFun_differentiableOn

/-- info: 'TDLean.Spectral.CLHolo2.LFun_analyticOnNhd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo2.LFun_analyticOnNhd

/-- info: 'TDLean.Spectral.CTwist341.tz_sq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwist341.tz_sq

/-- info: 'TDLean.Spectral.CTwist341.tper_prime' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwist341.tper_prime

/-- info: 'TDLean.Spectral.CTwist341.three_four_one_of_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwist341.three_four_one_of_sq

/-- info: 'TDLean.Spectral.CTwist341.three_four_one_dirichletCharacter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwist341.three_four_one_dirichletCharacter

/-- info: 'TDLean.Spectral.CTwist341.tz12_eq_dcharMC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwist341.tz12_eq_dcharMC

/-- info: 'TDLean.Spectral.ZetaNeg13.zeta_ext_neg13' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg13.zeta_ext_neg13

/-- info: 'TDLean.Spectral.ZetaNeg13.zetaFE_neg13' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg13.zetaFE_neg13

/-- info: 'TDLean.Spectral.ZetaNeg13.bernoulli'_fourteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg13.bernoulli'_fourteen

/-- info: 'TDLean.Spectral.ZetaNeg13.zeta_ext_neg13_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg13.zeta_ext_neg13_bernoulli

/-- info: 'TDLean.Spectral.CZetaXiComplex.XiC_completed_complex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaXiComplex.XiC_completed_complex

/-- info: 'TDLean.Spectral.CZetaXiComplex.XiC_eq_RHSz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaXiComplex.XiC_eq_RHSz

/-- info: 'TDLean.Spectral.CZetaXiComplex.RHSz_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaXiComplex.RHSz_eq

/-- info: 'TDLean.Spectral.CZetaXiComplex.RHSz_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaXiComplex.RHSz_one

/-- info: 'TDLean.Spectral.CZetaXiComplex.xi_eq_completed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaXiComplex.xi_eq_completed

/-- info: 'TDLean.Spectral.GammaExpLog.exp_tterm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExpLog.exp_tterm

/-- info: 'TDLean.Spectral.GammaExpLog.Cexpf_Lf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExpLog.Cexpf_Lf

/-- info: 'TDLean.Spectral.GammaExpLog.Wc_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExpLog.Wc_ne0

/-- info: 'TDLean.Spectral.GammaExpLog.Wc_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExpLog.Wc_eq_zero_iff

/-- info: 'TDLean.Spectral.GammaExpLog.inv_Gamma_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExpLog.inv_Gamma_eq

/-- info: 'TDLean.Spectral.NewmanTransform.LTN_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTransform.LTN_ML

/-- info: 'TDLean.Spectral.NewmanTransform.LTN_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTransform.LTN_eq

/-- info: 'TDLean.Spectral.NewmanTransform.LTN_tendsto_gNewman' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTransform.LTN_tendsto_gNewman

/-- info: 'TDLean.Spectral.NewmanTransform.LTN_ML_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTransform.LTN_ML_sharp

/-- info: 'TDLean.Spectral.SelbergDlogControl.dlog_split_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogControl.dlog_split_bound

/-- info: 'TDLean.Spectral.SelbergDlogControl.dlog_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogControl.dlog_upper

/-- info: 'TDLean.Spectral.SelbergDlogControl.Dlogf_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogControl.Dlogf_tendsto

/-- info: 'TDLean.Spectral.SelbergDlogControl.wnt_mass_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogControl.wnt_mass_tendsto

/-- info: 'TDLean.Spectral.SelbergDlogControl.wnt_mass_not_littleo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogControl.wnt_mass_not_littleo

/-- info: 'TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass

/-- info: 'TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass_sum

/-- info: 'TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergLambda2Dip.lam2_interval_mass_le

/-- info: 'TDLean.Spectral.SelbergLambda2Dip.lambda2_dip_of_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergLambda2Dip.lambda2_dip_of_pos

/-- info: 'TDLean.Spectral.SelbergStarSigned.star_signed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergStarSigned.star_signed

/-- info: 'TDLean.Spectral.SelbergStarSigned.star_signed_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergStarSigned.star_signed_log

/-- info: 'TDLean.Spectral.SelbergStarSigned.signed_weight_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergStarSigned.signed_weight_eq

/-- info: 'TDLean.Spectral.SelbergStarSigned.signed_deg2_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergStarSigned.signed_deg2_tendsto

/-- info: 'TDLean.Spectral.XiFiniteFactor.xi_finite_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteFactor.xi_finite_factor

/-- info: 'TDLean.Spectral.XiFiniteFactor.xi_ne_poly_mul_zeroFree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteFactor.xi_ne_poly_mul_zeroFree

/-- info: 'TDLean.Spectral.XiFiniteFactor.not_Hall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteFactor.not_Hall

/-- info: 'TDLean.Spectral.XiFiniteFactor.xi_zeros_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteFactor.xi_zeros_infinite

/-- info: 'TDLean.Spectral.XiFiniteFactor.FE_xi_zeros_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteFactor.FE_xi_zeros_infinite

/-- info: 'TDLean.Spectral.XiGoodRadius.xi_good_radius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGoodRadius.xi_good_radius

/-- info: 'TDLean.Spectral.XiGoodRadius.xi_good_radius_ncard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGoodRadius.xi_good_radius_ncard

/-- info: 'TDLean.Spectral.XiGoodRadius.xi_good_radius_explicit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGoodRadius.xi_good_radius_explicit

/-- info: 'TDLean.Spectral.XiHgrow.xi_Hgrow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHgrow.xi_Hgrow

/-- info: 'TDLean.Spectral.XiHgrow.ln4XiM_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHgrow.ln4XiM_bound

/-- info: 'TDLean.Spectral.XiHgrow.xi_sum_inv_sq_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHgrow.xi_sum_inv_sq_uncond

/-- info: 'TDLean.Spectral.XiHgrow.xi_sum_inv_sq_mult_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHgrow.xi_sum_inv_sq_mult_uncond

