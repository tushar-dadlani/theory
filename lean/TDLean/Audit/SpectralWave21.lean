/-
  TDLean.Audit.SpectralWave21 -- axiom guards for: Spectral theory -- wave 21 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinCycQuot
import TDLean.Spectral.CEisensteinPiDivJ
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.FourierConvergeLoc
import TDLean.Spectral.FourierCosSin
import TDLean.Spectral.FourierMode
import TDLean.Spectral.GaussCoeffTrue
import TDLean.Spectral.HyperbolaDouble
import TDLean.Spectral.LogGeomSeries
import TDLean.Spectral.MertensThirdReduction
import TDLean.Spectral.NewmanG
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergDynamics

/-! ### Spectral theory -- wave 21 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinCycQuot.ceq_iff_ideal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCycQuot.ceq_iff_ideal

/-- info: 'TDLean.Spectral.CEisensteinCycQuot.ceq_iff_mem_span' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCycQuot.ceq_iff_mem_span

/-- info: 'TDLean.Spectral.CEisensteinCycQuot.ceq_cmul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCycQuot.ceq_cmul

/-- info: 'TDLean.Spectral.CEisensteinCycQuot.czeta_primitive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCycQuot.czeta_primitive

/-- info: 'TDLean.Spectral.CEisensteinCycQuot.cyc_orthogonality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCycQuot.cyc_orthogonality

/-- info: 'TDLean.Spectral.CEisensteinPiDivJ.power_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPiDivJ.power_sum

/-- info: 'TDLean.Spectral.CEisensteinPiDivJ.power_sum_top' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPiDivJ.power_sum_top

/-- info: 'TDLean.Spectral.CEisensteinPiDivJ.poly_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPiDivJ.poly_sum

/-- info: 'TDLean.Spectral.CEisensteinPiDivJ.pi_dvd_Jsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPiDivJ.pi_dvd_Jsum

/-- info: 'TDLean.Spectral.CEisensteinPiDivJ.jacobi_eq_primary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPiDivJ.jacobi_eq_primary

/-- info: 'TDLean.Spectral.CVonMangoldtZeta.conv_term_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtZeta.conv_term_eq

/-- info: 'TDLean.Spectral.CVonMangoldtZeta.phi_eq_neg_zeta_ratio' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtZeta.phi_eq_neg_zeta_ratio

/-- info: 'TDLean.Spectral.CVonMangoldtZeta.phi_mul_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtZeta.phi_mul_zetaSeries

/-- info: 'TDLean.Spectral.CVonMangoldtZeta.phi_eq_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtZeta.phi_eq_neg_logDeriv

/-- info: 'TDLean.Spectral.FourierConvergeLoc.fourier_pointwise_loc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConvergeLoc.fourier_pointwise_loc

/-- info: 'TDLean.Spectral.FourierConvergeLoc.integral_expand_loc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConvergeLoc.integral_expand_loc

/-- info: 'TDLean.Spectral.FourierConvergeLoc.loc_strictly_weaker' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConvergeLoc.loc_strictly_weaker

/-- info: 'TDLean.Spectral.FourierCosSin.fourier_cos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierCosSin.fourier_cos

/-- info: 'TDLean.Spectral.FourierCosSin.fourier_sin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierCosSin.fourier_sin

/-- info: 'TDLean.Spectral.FourierCosSin.SN_cos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierCosSin.SN_cos

/-- info: 'TDLean.Spectral.FourierCosSin.SN_sin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierCosSin.SN_sin

/-- info: 'TDLean.Spectral.FourierCosSin.integral_cos_mul_cos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierCosSin.integral_cos_mul_cos

/-- info: 'TDLean.Spectral.FourierMode.fourier_cos_mode' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierMode.fourier_cos_mode

/-- info: 'TDLean.Spectral.FourierMode.fourier_sin_mode' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierMode.fourier_sin_mode

/-- info: 'TDLean.Spectral.FourierMode.Hg_cos_mode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierMode.Hg_cos_mode

/-- info: 'TDLean.Spectral.FourierMode.SN_cos_mode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierMode.SN_cos_mode

/-- info: 'TDLean.Spectral.FourierMode.SN_sin_mode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierMode.SN_sin_mode

/-- info: 'TDLean.Spectral.GaussCoeffTrue.coeff_true' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffTrue.coeff_true

/-- info: 'TDLean.Spectral.GaussCoeffTrue.gTheta_tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffTrue.gTheta_tail_bound

/-- info: 'TDLean.Spectral.GaussCoeffTrue.coeff_true_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffTrue.coeff_true_int

/-- info: 'TDLean.Spectral.GaussCoeffTrue.sin_coeff_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffTrue.sin_coeff_zero

/-- info: 'TDLean.Spectral.HyperbolaDouble.Bt_double' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaDouble.Bt_double

/-- info: 'TDLean.Spectral.HyperbolaDouble.Bt_inner' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaDouble.Bt_inner

/-- info: 'TDLean.Spectral.HyperbolaDouble.Bt_eq_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaDouble.Bt_eq_mul

/-- info: 'TDLean.Spectral.HyperbolaDouble.Bt_double_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaDouble.Bt_double_sum

/-- info: 'TDLean.Spectral.LogGeomSeries.log_geom_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogGeomSeries.log_geom_series

/-- info: 'TDLean.Spectral.LogGeomSeries.hasSum_log_geom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogGeomSeries.hasSum_log_geom

/-- info: 'TDLean.Spectral.LogGeomSeries.logCVU' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogGeomSeries.logCVU

/-- info: 'TDLean.Spectral.LogGeomSeries.G_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogGeomSeries.G_deriv

/-- info: 'TDLean.Spectral.LogGeomSeries.remainder_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogGeomSeries.remainder_bound

/-- info: 'TDLean.Spectral.MertensThirdReduction.mertens_third_from_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdReduction.mertens_third_from_second

/-- info: 'TDLean.Spectral.MertensThirdReduction.mertens_third_log_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdReduction.mertens_third_log_form

/-- info: 'TDLean.Spectral.MertensThirdReduction.mertens_deep_input_iff_log_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdReduction.mertens_deep_input_iff_log_form

/-- info: 'TDLean.Spectral.MertensThirdReduction.mertens_deep_input_iff_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdReduction.mertens_deep_input_iff_product

/-- info: 'TDLean.Spectral.NewmanG.step_transform_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanG.step_transform_cv

/-- info: 'TDLean.Spectral.NewmanG.step_transform_laplace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanG.step_transform_laplace

/-- info: 'TDLean.Spectral.NewmanG.newman_g_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanG.newman_g_cv

/-- info: 'TDLean.Spectral.NewmanG.newman_g_cv_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanG.newman_g_cv_neg_logDeriv

/-- info: 'TDLean.Spectral.SelbergAverage.selberg_average' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverage.selberg_average

/-- info: 'TDLean.Spectral.SelbergAverage.selberg_average_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverage.selberg_average_sharp

/-- info: 'TDLean.Spectral.SelbergAverage.Vrem_eq_abs_Vsig' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverage.Vrem_eq_abs_Vsig

/-- info: 'TDLean.Spectral.SelbergAverage.Vrem_tendsto_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverage.Vrem_tendsto_zero

/-- info: 'TDLean.Spectral.SelbergDynamics.Rem_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDynamics.Rem_step

/-- info: 'TDLean.Spectral.SelbergDynamics.plateau_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDynamics.plateau_pos

/-- info: 'TDLean.Spectral.SelbergDynamics.crossing_band' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDynamics.crossing_band

/-- info: 'TDLean.Spectral.SelbergDynamics.sigma_crossing_dip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDynamics.sigma_crossing_dip

/-- info: 'TDLean.Spectral.SelbergDynamics.eventually_no_excursion' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDynamics.eventually_no_excursion

