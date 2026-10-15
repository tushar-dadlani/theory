/-
  TDLean.Audit.SpectralWave22 -- axiom guards for: Spectral theory -- wave 22 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CDiagOperator
import TDLean.Spectral.CEisensteinGaussSum
import TDLean.Spectral.CEulerProductFull
import TDLean.Spectral.CPPowTail
import TDLean.Spectral.CPhiZetaLower
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.EulerFactorLog
import TDLean.Spectral.ExpTailIntegral
import TDLean.Spectral.FourierTrigPoly
import TDLean.Spectral.GaussFourierCoeff
import TDLean.Spectral.HyperbolaBridges
import TDLean.Spectral.JensenIntegral
import TDLean.Spectral.ScaleMeasure
import TDLean.Spectral.SelbergCollapse
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.StarInequality

/-! ### Spectral theory -- wave 22 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CDiagOperator.trace_cv_Phi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDiagOperator.trace_cv_Phi

/-- info: 'TDLean.Spectral.CDiagOperator.trace_cv_neg_zeta_ratio' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDiagOperator.trace_cv_neg_zeta_ratio

/-- info: 'TDLean.Spectral.CDiagOperator.trace_tendsto_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDiagOperator.trace_tendsto_logDeriv

/-- info: 'TDLean.Spectral.CDiagOperator.CDmulL_hasEigenvalue_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDiagOperator.CDmulL_hasEigenvalue_iff

/-- info: 'TDLean.Spectral.CDiagOperator.Cdiag_elt_Cmod_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDiagOperator.Cdiag_elt_Cmod_real

/-- info: 'TDLean.Spectral.CEisensteinGaussSum.gauss_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGaussSum.gauss_norm

/-- info: 'TDLean.Spectral.CEisensteinGaussSum.gauss_square' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGaussSum.gauss_square

/-- info: 'TDLean.Spectral.CEisensteinGaussSum.gauss_cube' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGaussSum.gauss_cube

/-- info: 'TDLean.Spectral.CEisensteinGaussSum.gauss_cube_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGaussSum.gauss_cube_mathlib

/-- info: 'TDLean.Spectral.CEisensteinGaussSum.toAMA_gs_eq_gaussSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGaussSum.toAMA_gs_eq_gaussSum

/-- info: 'TDLean.Spectral.CEulerProductFull.EF_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductFull.EF_cv

/-- info: 'TDLean.Spectral.CEulerProductFull.EF_tendsto_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductFull.EF_tendsto_zetaSeries

/-- info: 'TDLean.Spectral.CEulerProductFull.EF_cEF_maj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductFull.EF_cEF_maj

/-- info: 'TDLean.Spectral.CEulerProductFull.Cwprod_diff_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductFull.Cwprod_diff_bound

/-- info: 'TDLean.Spectral.CPPowTail.ppow_tail_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPPowTail.ppow_tail_bound

/-- info: 'TDLean.Spectral.CPPowTail.ppow_tail_bound1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPPowTail.ppow_tail_bound1

/-- info: 'TDLean.Spectral.CPPowTail.ppow_tail_tsum_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPPowTail.ppow_tail_tsum_le

/-- info: 'TDLean.Spectral.CPPowTail.bpp_pos_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPPowTail.bpp_pos_iff

/-- info: 'TDLean.Spectral.CPPowTail.ppow_tail_bound_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPPowTail.ppow_tail_bound_coq

/-- info: 'TDLean.Spectral.CPhiZetaLower.PhiR_unbounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPhiZetaLower.PhiR_unbounded

/-- info: 'TDLean.Spectral.CPhiZetaLower.neg_logDeriv_zeta_tendsto_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPhiZetaLower.neg_logDeriv_zeta_tendsto_atTop

/-- info: 'TDLean.Spectral.CPhiZetaLower.hasSum_PhiR_term' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPhiZetaLower.hasSum_PhiR_term

/-- info: 'TDLean.Spectral.CPhiZetaLower.PhiR_eq_coq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPhiZetaLower.PhiR_eq_coq

/-- info: 'TDLean.Spectral.CountTwoCollapse.count_two_picture' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CountTwoCollapse.count_two_picture

/-- info: 'TDLean.Spectral.CountTwoCollapse.count_two_picture_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CountTwoCollapse.count_two_picture_coq

/-- info: 'TDLean.Spectral.CountTwoCollapse.neg2_pow_not_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CountTwoCollapse.neg2_pow_not_tendsto_atTop

/-- info: 'TDLean.Spectral.CountTwoCollapse.mean_eq_midpoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CountTwoCollapse.mean_eq_midpoint

/-- info: 'TDLean.Spectral.EulerFactorLog.per_prime_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorLog.per_prime_log

/-- info: 'TDLean.Spectral.EulerFactorLog.euler_factor_341' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorLog.euler_factor_341

/-- info: 'TDLean.Spectral.EulerFactorLog.per_prime_log_neg_r' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorLog.per_prime_log_neg_r

/-- info: 'TDLean.Spectral.EulerFactorLog.L_eq_re_neg_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorLog.L_eq_re_neg_log

/-- info: 'TDLean.Spectral.ExpTailIntegral.edk_improper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpTailIntegral.edk_improper

/-- info: 'TDLean.Spectral.ExpTailIntegral.edk_integral_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpTailIntegral.edk_integral_Ioi

/-- info: 'TDLean.Spectral.ExpTailIntegral.edk_pint_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpTailIntegral.edk_pint_all

/-- info: 'TDLean.Spectral.FourierTrigPoly.fourier_trig_poly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierTrigPoly.fourier_trig_poly

/-- info: 'TDLean.Spectral.FourierTrigPoly.Hg_poly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierTrigPoly.Hg_poly

/-- info: 'TDLean.Spectral.FourierTrigPoly.SN_trig_poly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierTrigPoly.SN_trig_poly

/-- info: 'TDLean.Spectral.GaussFourierCoeff.acoef_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourierCoeff.acoef_value

/-- info: 'TDLean.Spectral.GaussFourierCoeff.bcoef_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourierCoeff.bcoef_value

/-- info: 'TDLean.Spectral.GaussFourierCoeff.cov_step' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourierCoeff.cov_step

/-- info: 'TDLean.Spectral.GaussFourierCoeff.acoef_value_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourierCoeff.acoef_value_int

/-- info: 'TDLean.Spectral.HyperbolaBridges.bh_asym' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaBridges.bh_asym

/-- info: 'TDLean.Spectral.HyperbolaBridges.ach_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaBridges.ach_tail

/-- info: 'TDLean.Spectral.HyperbolaBridges.w1s_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaBridges.w1s_tail

/-- info: 'TDLean.Spectral.HyperbolaBridges.ach_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaBridges.ach_bounded

/-- info: 'TDLean.Spectral.JensenIntegral.jensen_log_kernel_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenIntegral.jensen_log_kernel_integral

/-- info: 'TDLean.Spectral.JensenIntegral.lsum_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenIntegral.lsum_unif

/-- info: 'TDLean.Spectral.JensenIntegral.jensen_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenIntegral.jensen_integral

/-- info: 'TDLean.Spectral.JensenIntegral.jensen_integral_complex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenIntegral.jensen_integral_complex

/-- info: 'TDLean.Spectral.ScaleMeasure.smeas_markov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ScaleMeasure.smeas_markov

/-- info: 'TDLean.Spectral.ScaleMeasure.spike_block_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ScaleMeasure.spike_block_pos

/-- info: 'TDLean.Spectral.ScaleMeasure.spike_block_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ScaleMeasure.spike_block_neg

/-- info: 'TDLean.Spectral.ScaleMeasure.smeas_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ScaleMeasure.smeas_eq_sum

/-- info: 'TDLean.Spectral.ScaleMeasure.level_set_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ScaleMeasure.level_set_finite

/-- info: 'TDLean.Spectral.SelbergCollapse.selberg_collapse' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergCollapse.selberg_collapse

/-- info: 'TDLean.Spectral.SelbergCollapse.collapse_hyps_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergCollapse.collapse_hyps_inconsistent

/-- info: 'TDLean.Spectral.SelbergCollapse.avg_below_iff_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergCollapse.avg_below_iff_pos

/-- info: 'TDLean.Spectral.SelbergCollapse.limsup_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergCollapse.limsup_eq_zero

/-- info: 'TDLean.Spectral.SelbergSignedExtremes.alpha_eq_max' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedExtremes.alpha_eq_max

/-- info: 'TDLean.Spectral.SelbergSignedExtremes.alpha_eq_max_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedExtremes.alpha_eq_max_filter

/-- info: 'TDLean.Spectral.SelbergSignedExtremes.extremes_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedExtremes.extremes_eq_zero

/-- info: 'TDLean.Spectral.StarInequality.star_inequality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StarInequality.star_inequality

/-- info: 'TDLean.Spectral.StarInequality.star_inequality_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StarInequality.star_inequality_log

/-- info: 'TDLean.Spectral.StarInequality.log_floor_diff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StarInequality.log_floor_diff

/-- info: 'TDLean.Spectral.StarInequality.star_reindex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StarInequality.star_reindex

