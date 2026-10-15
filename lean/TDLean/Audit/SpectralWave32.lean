/-
  TDLean.Audit.SpectralWave32 -- axiom guards for: Spectral theory -- wave 32 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta4Value
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.CAnalyticTowerF
import TDLean.Spectral.CCauchyDeriv
import TDLean.Spectral.CCentreBound
import TDLean.Spectral.CSegIntCont
import TDLean.Spectral.CTaylorRem
import TDLean.Spectral.CTruncCauchyDom
import TDLean.Spectral.ExplicitFormulaPole01
import TDLean.Spectral.IntegrandLip4
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.PerronGt1
import TDLean.Spectral.PerronIdentity
import TDLean.Spectral.ReTCTailBound
import TDLean.Spectral.SelfDualCenter
import TDLean.Spectral.XSpaceWire
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.XiReflection
import TDLean.Spectral.XirIntegralReduction
import TDLean.Spectral.ZetaCrit
import TDLean.Spectral.ZetaLineS
import TDLean.Spectral.ZetaXiLink

/-! ### Spectral theory -- wave 32 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta4Value.zeta_cont_4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4Value.zeta_cont_4

/-- info: 'TDLean.Spectral.BaselZeta4Value.zpart4_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4Value.zpart4_cv

/-- info: 'TDLean.Spectral.BaselZeta4Value.zetaCont_four' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4Value.zetaCont_four

/-- info: 'TDLean.Spectral.BaselZeta4Value.hasSum_zterm4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4Value.hasSum_zterm4

/-- info: 'TDLean.Spectral.BerryKeatingDilation.spec_Bxi_xir' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingDilation.spec_Bxi_xir

/-- info: 'TDLean.Spectral.BerryKeatingDilation.hilbert_polya_target_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingDilation.hilbert_polya_target_iff

/-- info: 'TDLean.Spectral.BerryKeatingDilation.countable_critical_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingDilation.countable_critical_zeros

/-- info: 'TDLean.Spectral.BerryKeatingDilation.Hdil_spectrum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingDilation.Hdil_spectrum

/-- info: 'TDLean.Spectral.BerryKeatingDilation.RH_zeros_are_Bxi_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingDilation.RH_zeros_are_Bxi_spectrum

/-- info: 'TDLean.Spectral.CAnalyticTowerF.fseq0_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTowerF.fseq0_eq

/-- info: 'TDLean.Spectral.CAnalyticTowerF.fseq_cont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTowerF.fseq_cont

/-- info: 'TDLean.Spectral.CAnalyticTowerF.fseq_bd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTowerF.fseq_bd

/-- info: 'TDLean.Spectral.CAnalyticTowerF.continuous_fseq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTowerF.continuous_fseq

/-- info: 'TDLean.Spectral.CAnalyticTowerF.fseq_bd'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTowerF.fseq_bd'

/-- info: 'TDLean.Spectral.CCauchyDeriv.cauchy_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyDeriv.cauchy_deriv

/-- info: 'TDLean.Spectral.CCauchyDeriv.cauchy_deriv_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyDeriv.cauchy_deriv_differentiable

/-- info: 'TDLean.Spectral.CCauchyDeriv.cauchy_deriv_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyDeriv.cauchy_deriv_circleIntegral

/-- info: 'TDLean.Spectral.CCauchyDeriv.cauchy_deriv_eq_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyDeriv.cauchy_deriv_eq_circleIntegral

/-- info: 'TDLean.Spectral.CCentreBound.centre_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCentreBound.centre_bound

/-- info: 'TDLean.Spectral.CCentreBound.centre_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCentreBound.centre_bound_sharp

/-- info: 'TDLean.Spectral.CCentreBound.centre_bound_diffContOnCl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCentreBound.centre_bound_diffContOnCl

/-- info: 'TDLean.Spectral.CCentreBound.Cmod_2PIi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCentreBound.Cmod_2PIi

/-- info: 'TDLean.Spectral.CSegIntCont.seg_int_endpoint_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegIntCont.seg_int_endpoint_cont

/-- info: 'TDLean.Spectral.CSegIntCont.seg_int_cmod_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegIntCont.seg_int_cmod_cont

/-- info: 'TDLean.Spectral.CSegIntCont.seg_f_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegIntCont.seg_f_unif

/-- info: 'TDLean.Spectral.CSegIntCont.continuous_seg_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegIntCont.continuous_seg_int

/-- info: 'TDLean.Spectral.CTaylorRem.taylor_center_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRem.taylor_center_zero

/-- info: 'TDLean.Spectral.CTaylorRem.taylor_remainder' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRem.taylor_remainder

/-- info: 'TDLean.Spectral.CTaylorRem.rem_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRem.rem_ML

/-- info: 'TDLean.Spectral.CTaylorRem.pki_integral_eq_iteratedDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRem.pki_integral_eq_iteratedDeriv

/-- info: 'TDLean.Spectral.CTaylorRem.eq_zero_of_taylor_coeffs_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRem.eq_zero_of_taylor_coeffs_zero

/-- info: 'TDLean.Spectral.CTruncCauchyDom.trunc_cauchy_dom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchyDom.trunc_cauchy_dom

/-- info: 'TDLean.Spectral.CTruncCauchyDom.rphi_holo_off_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchyDom.rphi_holo_off_gen

/-- info: 'TDLean.Spectral.CTruncCauchyDom.differentiableOn_of_dom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchyDom.differentiableOn_of_dom

/-- info: 'TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01

/-- info: 'TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01_all

/-- info: 'TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPole01.rect_residue_pole01_cpow

/-- info: 'TDLean.Spectral.ExplicitFormulaPole01.edge01' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPole01.edge01

/-- info: 'TDLean.Spectral.IntegrandLip4.gint_simpson' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip4.gint_simpson

/-- info: 'TDLean.Spectral.IntegrandLip4.d3gint_lip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip4.d3gint_lip

/-- info: 'TDLean.Spectral.IntegrandLip4.G4_bdd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip4.G4_bdd

/-- info: 'TDLean.Spectral.IntegrandLip4.iteratedDeriv_gint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip4.iteratedDeriv_gint

/-- info: 'TDLean.Spectral.IntegrandLip4.gint_simpson_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip4.gint_simpson_integral

/-- info: 'TDLean.Spectral.JensenMultiZero.jensen_multi_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZero.jensen_multi_zero

/-- info: 'TDLean.Spectral.JensenMultiZero.integral_log_norm_multi_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZero.integral_log_norm_multi_zero

/-- info: 'TDLean.Spectral.JensenMultiZero.circleAverage_log_norm_multi_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZero.circleAverage_log_norm_multi_zero

/-- info: 'TDLean.Spectral.JensenMultiZero.circleAverage_log_norm_multi_zero_jensen' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZero.circleAverage_log_norm_multi_zero_jensen

/-- info: 'TDLean.Spectral.JensenMultiZero.jensen_multi_zero_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZero.jensen_multi_zero_exp

/-- info: 'TDLean.Spectral.LaplaceFull.gfull_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplaceFull.gfull_tail

/-- info: 'TDLean.Spectral.LaplaceFull.gfull_tail_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplaceFull.gfull_tail_sharp

/-- info: 'TDLean.Spectral.LaplaceFull.gfull_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplaceFull.gfull_cv

/-- info: 'TDLean.Spectral.LaplaceFull.LT_tail_bound'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplaceFull.LT_tail_bound'

/-- info: 'TDLean.Spectral.LaplaceFull.LT_eq_gT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplaceFull.LT_eq_gT

/-- info: 'TDLean.Spectral.PerronGt1.perron_gt1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronGt1.perron_gt1

/-- info: 'TDLean.Spectral.PerronGt1.perron_gt1_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronGt1.perron_gt1_sharp

/-- info: 'TDLean.Spectral.PerronGt1.perron_gt1_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronGt1.perron_gt1_cpow

/-- info: 'TDLean.Spectral.PerronGt1.vperron_error_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronGt1.vperron_error_eq

/-- info: 'TDLean.Spectral.PerronGt1.left_edge_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronGt1.left_edge_bound_sharp

/-- info: 'TDLean.Spectral.PerronIdentity.perron_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronIdentity.perron_identity

/-- info: 'TDLean.Spectral.PerronIdentity.perron_identity_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronIdentity.perron_identity_hasSum

/-- info: 'TDLean.Spectral.PerronIdentity.perron_identity_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronIdentity.perron_identity_logDeriv

/-- info: 'TDLean.Spectral.PerronIdentity.unif_limit_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronIdentity.unif_limit_cont

/-- info: 'TDLean.Spectral.PerronIdentity.pterm_Gint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronIdentity.pterm_Gint

/-- info: 'TDLean.Spectral.ReTCTailBound.ReTC_tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCTailBound.ReTC_tail_bound

/-- info: 'TDLean.Spectral.ReTCTailBound.TC_tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCTailBound.TC_tail_bound

/-- info: 'TDLean.Spectral.ReTCTailBound.xir_eq_ReTC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCTailBound.xir_eq_ReTC

/-- info: 'TDLean.Spectral.ReTCTailBound.xir_approx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCTailBound.xir_approx

/-- info: 'TDLean.Spectral.SelfDualCenter.self_dual_center' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfDualCenter.self_dual_center

/-- info: 'TDLean.Spectral.SelfDualCenter.self_dual_is_coherence' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfDualCenter.self_dual_is_coherence

/-- info: 'TDLean.Spectral.SelfDualCenter.critical_line_pinned' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfDualCenter.critical_line_pinned

/-- info: 'TDLean.Spectral.SelfDualCenter.wrefl_symmetry_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfDualCenter.wrefl_symmetry_iff

/-- info: 'TDLean.Spectral.XSpaceWire.Re_wkerC_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceWire.Re_wkerC_crit

/-- info: 'TDLean.Spectral.XSpaceWire.gint_from_wker' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceWire.gint_from_wker

/-- info: 'TDLean.Spectral.XSpaceWire.ReTC_xspace' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceWire.ReTC_xspace

/-- info: 'TDLean.Spectral.XSpaceWire.ReTC_xspace_tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceWire.ReTC_xspace_tail_bound

/-- info: 'TDLean.Spectral.XSpaceWire.xir_approx_xspace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceWire.xir_approx_xspace

/-- info: 'TDLean.Spectral.XiGrowthBound.TC_mod_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGrowthBound.TC_mod_le

/-- info: 'TDLean.Spectral.XiGrowthBound.XiC_growth' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGrowthBound.XiC_growth

/-- info: 'TDLean.Spectral.XiGrowthBound.XiC_order1_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGrowthBound.XiC_order1_bound

/-- info: 'TDLean.Spectral.XiGrowthBound.xi_order1_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGrowthBound.xi_order1_bound

/-- info: 'TDLean.Spectral.XiReflection.Gam_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiReflection.Gam_pos

/-- info: 'TDLean.Spectral.XiReflection.functional_equation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiReflection.functional_equation

/-- info: 'TDLean.Spectral.XiReflection.zeta_solved' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiReflection.zeta_solved

/-- info: 'TDLean.Spectral.XiReflection.Xi_completed_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiReflection.Xi_completed_all

/-- info: 'TDLean.Spectral.XiReflection.zeta_solved_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiReflection.zeta_solved_all

/-- info: 'TDLean.Spectral.XirIntegralReduction.xir_reduction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirIntegralReduction.xir_reduction

/-- info: 'TDLean.Spectral.XirIntegralReduction.xir_reduction'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirIntegralReduction.xir_reduction'

/-- info: 'TDLean.Spectral.XirIntegralReduction.TC_mirror' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirIntegralReduction.TC_mirror

/-- info: 'TDLean.Spectral.XirIntegralReduction.xir_eq_Zline' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirIntegralReduction.xir_eq_Zline

/-- info: 'TDLean.Spectral.XirIntegralReduction.ReTC_crit_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirIntegralReduction.ReTC_crit_integral

/-- info: 'TDLean.Spectral.ZetaCrit.Re_gC_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCrit.Re_gC_crit

/-- info: 'TDLean.Spectral.ZetaCrit.Im_gC_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCrit.Im_gC_crit

/-- info: 'TDLean.Spectral.ZetaCrit.Re_GC_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCrit.Re_GC_crit

/-- info: 'TDLean.Spectral.ZetaCrit.Im_GC_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCrit.Im_GC_crit

/-- info: 'TDLean.Spectral.ZetaCrit.gC_crit_eq_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCrit.gC_crit_eq_cpow

/-- info: 'TDLean.Spectral.ZetaLineS.Dts_pos_iff_ne_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineS.Dts_pos_iff_ne_one

/-- info: 'TDLean.Spectral.ZetaLineS.Re_GC_line'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineS.Re_GC_line'

/-- info: 'TDLean.Spectral.ZetaLineS.Im_GC_line'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineS.Im_GC_line'

/-- info: 'TDLean.Spectral.ZetaLineS.Re_Cinv_line'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineS.Re_Cinv_line'

/-- info: 'TDLean.Spectral.ZetaLineS.gC_line_eq_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineS.gC_line_eq_cpow

/-- info: 'TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta

/-- info: 'TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta_Gamma

/-- info: 'TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaXiLink.XiC_is_completed_zeta_zetaCont

/-- info: 'TDLean.Spectral.ZetaXiLink.XiC_real_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaXiLink.XiC_real_ne_zero

