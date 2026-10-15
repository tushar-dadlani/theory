/-
  TDLean.Audit.SpectralWave33 -- axiom guards for: Spectral theory -- wave 33 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta6Value
import TDLean.Spectral.CCoeffTwo
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CIdentityZero
import TDLean.Spectral.CLogDerivList
import TDLean.Spectral.CTaylorRemDom
import TDLean.Spectral.CTruncKernel
import TDLean.Spectral.DilationBoundary
import TDLean.Spectral.ExplicitFormulaResidueThm
import TDLean.Spectral.JensenCount
import TDLean.Spectral.LaplacePhi
import TDLean.Spectral.NewmanArc
import TDLean.Spectral.NewmanLeft
import TDLean.Spectral.NewmanLimits
import TDLean.Spectral.PerronLt1
import TDLean.Spectral.ReTCQuad
import TDLean.Spectral.ReTCSimpson
import TDLean.Spectral.SelfAdjointExtension
import TDLean.Spectral.XiHlow
import TDLean.Spectral.XiRealGrowth
import TDLean.Spectral.XiTwoSided
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.ZeroFreeMVPDisk
import TDLean.Spectral.ZetaEnclose
import TDLean.Spectral.ZetaFunctionalEq

/-! ### Spectral theory -- wave 33 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta6Value.zeta_cont_6' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6Value.zeta_cont_6

/-- info: 'TDLean.Spectral.BaselZeta6Value.zpart6_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6Value.zpart6_cv

/-- info: 'TDLean.Spectral.BaselZeta6Value.zetaCont_six' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6Value.zetaCont_six

/-- info: 'TDLean.Spectral.BaselZeta6Value.hasSum_zterm6' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6Value.hasSum_zterm6

/-- info: 'TDLean.Spectral.CCoeffTwo.second_deriv_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCoeffTwo.second_deriv_circle

/-- info: 'TDLean.Spectral.CCoeffTwo.second_deriv_circle'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCoeffTwo.second_deriv_circle'

/-- info: 'TDLean.Spectral.CCoeffTwo.iteratedDeriv_two_eq_A2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCoeffTwo.iteratedDeriv_two_eq_A2

/-- info: 'TDLean.Spectral.CCoeffTwo.circleIntegral_eq_I_mul_A2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCoeffTwo.circleIntegral_eq_I_mul_A2

/-- info: 'TDLean.Spectral.CDerivHoloDisk.deriv_holo_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivHoloDisk.deriv_holo_disk

/-- info: 'TDLean.Spectral.CDerivHoloDisk.holo_deriv_fun' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivHoloDisk.holo_deriv_fun

/-- info: 'TDLean.Spectral.CDerivHoloDisk.deriv_holo_disk_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivHoloDisk.deriv_holo_disk_full

/-- info: 'TDLean.Spectral.CDerivHoloDisk.holo_deriv_fun_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivHoloDisk.holo_deriv_fun_open

/-- info: 'TDLean.Spectral.CIdentityZero.identity_at_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZero.identity_at_zero

/-- info: 'TDLean.Spectral.CIdentityZero.identity_at_zero_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZero.identity_at_zero_all

/-- info: 'TDLean.Spectral.CIdentityZero.identity_at_zero_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZero.identity_at_zero_entire

/-- info: 'TDLean.Spectral.CIdentityZero.fseq_eq_iteratedDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZero.fseq_eq_iteratedDeriv

/-- info: 'TDLean.Spectral.CLogDerivList.logderiv_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogDerivList.logderiv_split

/-- info: 'TDLean.Spectral.CLogDerivList.prodfac_logderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogDerivList.prodfac_logderiv

/-- info: 'TDLean.Spectral.CLogDerivList.logDeriv_prodfac_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogDerivList.logDeriv_prodfac_mul

/-- info: 'TDLean.Spectral.CLogDerivList.lsum_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogDerivList.lsum_eq_sum

/-- info: 'TDLean.Spectral.CTaylorRemDom.taylor_center_zero_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRemDom.taylor_center_zero_D

/-- info: 'TDLean.Spectral.CTaylorRemDom.kki_cauchy_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRemDom.kki_cauchy_D

/-- info: 'TDLean.Spectral.CTaylorRemDom.taylor_center_zero_diffContOnCl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRemDom.taylor_center_zero_diffContOnCl

/-- info: 'TDLean.Spectral.CTaylorRemDom.pki_D_integral_eq_iteratedDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRemDom.pki_D_integral_eq_iteratedDeriv

/-- info: 'TDLean.Spectral.CTaylorRemDom.eqOn_zero_of_taylor_coeffs_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylorRemDom.eqOn_zero_of_taylor_coeffs_zero

/-- info: 'TDLean.Spectral.CTruncKernel.trunc_kernel_dom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncKernel.trunc_kernel_dom

/-- info: 'TDLean.Spectral.CTruncKernel.truncContour_mul_newmanKernel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncKernel.truncContour_mul_newmanKernel

/-- info: 'TDLean.Spectral.CTruncKernel.pathint_trunc_eq_truncContour' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncKernel.pathint_trunc_eq_truncContour

/-- info: 'TDLean.Spectral.CTruncKernel.Klin_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncKernel.Klin_holo

/-- info: 'TDLean.Spectral.DilationBoundary.Bxi_even' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DilationBoundary.Bxi_even

/-- info: 'TDLean.Spectral.DilationBoundary.Bxi_no_offaxis_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DilationBoundary.Bxi_no_offaxis_zero

/-- info: 'TDLean.Spectral.DilationBoundary.crit_on_axis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DilationBoundary.crit_on_axis

/-- info: 'TDLean.Spectral.DilationBoundary.Sphase_eq_ite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DilationBoundary.Sphase_eq_ite

/-- info: 'TDLean.Spectral.DilationBoundary.Bxi_eq_xi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DilationBoundary.Bxi_eq_xi

/-- info: 'TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole

/-- info: 'TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_all

/-- info: 'TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_cpow

/-- info: 'TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_eq_circleIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaResidueThm.residue_theorem_1pole_eq_circleIntegral

/-- info: 'TDLean.Spectral.JensenCount.jensen_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCount.jensen_count

/-- info: 'TDLean.Spectral.JensenCount.count_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCount.count_bound

/-- info: 'TDLean.Spectral.JensenCount.count_bound_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCount.count_bound_gen

/-- info: 'TDLean.Spectral.JensenCount.jensen_count_circleAverage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCount.jensen_count_circleAverage

/-- info: 'TDLean.Spectral.JensenCount.count_le_eq_countP' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCount.count_le_eq_countP

/-- info: 'TDLean.Spectral.LaplacePhi.laplace_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplacePhi.laplace_one

/-- info: 'TDLean.Spectral.LaplacePhi.laplace_one_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplacePhi.laplace_one_integral

/-- info: 'TDLean.Spectral.LaplacePhi.gfull_fNewman_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplacePhi.gfull_fNewman_eq

/-- info: 'TDLean.Spectral.LaplacePhi.newman_g_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LaplacePhi.newman_g_identity

/-- info: 'TDLean.Spectral.NewmanArc.right_arc_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArc.right_arc_bound

/-- info: 'TDLean.Spectral.NewmanArc.right_arc_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArc.right_arc_bound_sharp

/-- info: 'TDLean.Spectral.NewmanArc.right_semicircle_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArc.right_semicircle_bound

/-- info: 'TDLean.Spectral.NewmanLeft.LT_left_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLeft.LT_left_bound

/-- info: 'TDLean.Spectral.NewmanLeft.left_arc_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLeft.left_arc_bound

/-- info: 'TDLean.Spectral.NewmanLeft.left_arc_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLeft.left_arc_bound_sharp

/-- info: 'TDLean.Spectral.NewmanLeft.left_semicircle_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLeft.left_semicircle_bound

/-- info: 'TDLean.Spectral.NewmanLimits.exp_decay_T_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLimits.exp_decay_T_cv0

/-- info: 'TDLean.Spectral.NewmanLimits.bound_over_R_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLimits.bound_over_R_cv0

/-- info: 'TDLean.Spectral.NewmanLimits.newman_tauberian_link' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLimits.newman_tauberian_link

/-- info: 'TDLean.Spectral.NewmanLimits.newman_conclusion' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanLimits.newman_conclusion

/-- info: 'TDLean.Spectral.PerronLt1.perron_lt1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronLt1.perron_lt1

/-- info: 'TDLean.Spectral.PerronLt1.perron_lt1_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronLt1.perron_lt1_sharp

/-- info: 'TDLean.Spectral.PerronLt1.perron_lt1_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronLt1.perron_lt1_cpow

/-- info: 'TDLean.Spectral.PerronLt1.perron_lt1_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronLt1.perron_lt1_tendsto

/-- info: 'TDLean.Spectral.PerronLt1.right_rect_residue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronLt1.right_rect_residue

/-- info: 'TDLean.Spectral.ReTCQuad.ReTC_quadrature' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCQuad.ReTC_quadrature

/-- info: 'TDLean.Spectral.ReTCQuad.xir_quadrature' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCQuad.xir_quadrature

/-- info: 'TDLean.Spectral.ReTCQuad.Zline_quadrature' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCQuad.Zline_quadrature

/-- info: 'TDLean.Spectral.ReTCQuad.ReTC_quadrature_16_log5' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCQuad.ReTC_quadrature_16_log5

/-- info: 'TDLean.Spectral.ReTCSimpson.ReTC_simpson' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCSimpson.ReTC_simpson

/-- info: 'TDLean.Spectral.ReTCSimpson.xir_simpson' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCSimpson.xir_simpson

/-- info: 'TDLean.Spectral.ReTCSimpson.Zline_simpson' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCSimpson.Zline_simpson

/-- info: 'TDLean.Spectral.ReTCSimpson.ReTC_simpson_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReTCSimpson.ReTC_simpson_limit

/-- info: 'TDLean.Spectral.SelfAdjointExtension.icayley_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfAdjointExtension.icayley_real

/-- info: 'TDLean.Spectral.SelfAdjointExtension.extension_spectrum_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfAdjointExtension.extension_spectrum_real

/-- info: 'TDLean.Spectral.SelfAdjointExtension.cayleyEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfAdjointExtension.cayleyEquiv

/-- info: 'TDLean.Spectral.SelfAdjointExtension.hp_target_via_extension_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfAdjointExtension.hp_target_via_extension_iff

/-- info: 'TDLean.Spectral.XiHlow.Tgb_2_lt_quarter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlow.Tgb_2_lt_quarter

/-- info: 'TDLean.Spectral.XiHlow.xi_zero_mod_ge1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlow.xi_zero_mod_ge1

/-- info: 'TDLean.Spectral.XiHlow.zetaCont_zero_norm_ge1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlow.zetaCont_zero_norm_ge1

/-- info: 'TDLean.Spectral.XiHlow.xi_zero_norm_gt_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlow.xi_zero_norm_gt_two

/-- info: 'TDLean.Spectral.XiRealGrowth.xi_even_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRealGrowth.xi_even_value

/-- info: 'TDLean.Spectral.XiRealGrowth.xi_real_growth' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRealGrowth.xi_real_growth

/-- info: 'TDLean.Spectral.XiRealGrowth.xi_even_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRealGrowth.xi_even_eq

/-- info: 'TDLean.Spectral.XiRealGrowth.xi_even_superexponential' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRealGrowth.xi_even_superexponential

/-- info: 'TDLean.Spectral.XiTwoSided.two_sided_reflection' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTwoSided.two_sided_reflection

/-- info: 'TDLean.Spectral.XiTwoSided.Xic_symmetric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTwoSided.Xic_symmetric

/-- info: 'TDLean.Spectral.XiTwoSided.zeta_ext_eq_zetaFE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTwoSided.zeta_ext_eq_zetaFE

/-- info: 'TDLean.Spectral.XiTwoSided.GamH_eq_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTwoSided.GamH_eq_Gamma

/-- info: 'TDLean.Spectral.XiTwoSided.two_sided_reflection_fails_at_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTwoSided.two_sided_reflection_fails_at_three

/-- info: 'TDLean.Spectral.XirConstants.exp_pi_ub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirConstants.exp_pi_ub

/-- info: 'TDLean.Spectral.XirConstants.ET_ub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirConstants.ET_ub

/-- info: 'TDLean.Spectral.XirConstants.ET_ub2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirConstants.ET_ub2

/-- info: 'TDLean.Spectral.XirConstants.M4fin_22' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirConstants.M4fin_22

/-- info: 'TDLean.Spectral.XirConstants.M4fin_26' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirConstants.M4fin_26

/-- info: 'TDLean.Spectral.ZeroCounting.alternation_zeros' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCounting.alternation_zeros

/-- info: 'TDLean.Spectral.ZeroCounting.alternation_zeros_encard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCounting.alternation_zeros_encard

/-- info: 'TDLean.Spectral.ZeroCounting.sign_change_xi_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCounting.sign_change_xi_zero

/-- info: 'TDLean.Spectral.ZeroCounting.two_zeros_from_alternation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCounting.two_zeros_from_alternation

/-- info: 'TDLean.Spectral.ZeroFreeMVPDisk.zero_free_MVP_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVPDisk.zero_free_MVP_disk

/-- info: 'TDLean.Spectral.ZeroFreeMVPDisk.circleAverage_log_norm_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVPDisk.circleAverage_log_norm_disk

/-- info: 'TDLean.Spectral.ZeroFreeMVPDisk.zero_free_MVP_disk_one_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVPDisk.zero_free_MVP_disk_one_sub

/-- info: 'TDLean.Spectral.ZetaEnclose.Izeta2_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEnclose.Izeta2_sound

/-- info: 'TDLean.Spectral.ZetaEnclose.Izeta_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEnclose.Izeta_sound

/-- info: 'TDLean.Spectral.ZetaEnclose.Izeta2_sound_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEnclose.Izeta2_sound_zetaCont

/-- info: 'TDLean.Spectral.ZetaEnclose.zetaCont_half_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEnclose.zetaCont_half_enclosure

/-- info: 'TDLean.Spectral.ZetaFunctionalEq.LambdaC_FE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFunctionalEq.LambdaC_FE

/-- info: 'TDLean.Spectral.ZetaFunctionalEq.LambdaC_agree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFunctionalEq.LambdaC_agree

/-- info: 'TDLean.Spectral.ZetaFunctionalEq.LambdaC_eq_completedZeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFunctionalEq.LambdaC_eq_completedZeta

/-- info: 'TDLean.Spectral.ZetaFunctionalEq.LambdaC_eq_Gamma_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFunctionalEq.LambdaC_eq_Gamma_zetaCont

