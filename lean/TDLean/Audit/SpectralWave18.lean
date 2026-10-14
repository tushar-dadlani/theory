/-
  TDLean.Audit.SpectralWave18 -- axiom guards for: Spectral theory -- wave 18 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinJacobi
import TDLean.Spectral.CEulerFactorSmooth
import TDLean.Spectral.CLFamily
import TDLean.Spectral.CRealChar
import TDLean.Spectral.CVonMangoldtIntegral
import TDLean.Spectral.CharOrthogonality
import TDLean.Spectral.FourierKernelRep
import TDLean.Spectral.GaussSum
import TDLean.Spectral.LnLnLimits
import TDLean.Spectral.MertensTailBound
import TDLean.Spectral.SelbergMainTerm
import TDLean.Spectral.SelfPowerDynamics
import TDLean.Spectral.ThetaLimit

/-! ### Spectral theory -- wave 18 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinJacobi.jacobi_degenerate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJacobi.jacobi_degenerate

/-- info: 'TDLean.Spectral.CEisensteinJacobi.jacobi_degenerate_eq_jacobiSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJacobi.jacobi_degenerate_eq_jacobiSum

/-- info: 'TDLean.Spectral.CEisensteinJacobi.jacobiSum_chnMC_inv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJacobi.jacobiSum_chnMC_inv

/-- info: 'TDLean.Spectral.CEisensteinJacobi.chn_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJacobi.chn_conj

/-- info: 'TDLean.Spectral.CEisensteinJacobi.chisq_sum_zero_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJacobi.chisq_sum_zero_sq

/-- info: 'TDLean.Spectral.CEulerFactorSmooth.Ceuler_reindex_fin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerFactorSmooth.Ceuler_reindex_fin

/-- info: 'TDLean.Spectral.CEulerFactorSmooth.Cweight_code' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerFactorSmooth.Cweight_code

/-- info: 'TDLean.Spectral.CEulerFactorSmooth.euler_reindex_cpow_finset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerFactorSmooth.euler_reindex_cpow_finset

/-- info: 'TDLean.Spectral.CLFamily.dchar_distinct' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLFamily.dchar_distinct

/-- info: 'TDLean.Spectral.CLFamily.infinitely_many_moduli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLFamily.infinitely_many_moduli

/-- info: 'TDLean.Spectral.CLFamily.Cpow_w_inj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLFamily.Cpow_w_inj

/-- info: 'TDLean.Spectral.CLFamily.card_dirichletCharacter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLFamily.card_dirichletCharacter

/-- info: 'TDLean.Spectral.CRealChar.chz_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealChar.chz_mult

/-- info: 'TDLean.Spectral.CRealChar.fchi_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealChar.fchi_mult

/-- info: 'TDLean.Spectral.CRealChar.fchi_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealChar.fchi_nonneg

/-- info: 'TDLean.Spectral.CRealChar.fchi_sq_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealChar.fchi_sq_pos

/-- info: 'TDLean.Spectral.CRealChar.isQuadratic_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealChar.isQuadratic_dcharMC

/-- info: 'TDLean.Spectral.CVonMangoldtIntegral.phi_integral_rep' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtIntegral.phi_integral_rep

/-- info: 'TDLean.Spectral.CVonMangoldtIntegral.phi_correction_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtIntegral.phi_correction_cv

/-- info: 'TDLean.Spectral.CVonMangoldtIntegral.tendsto_integral_Phi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtIntegral.tendsto_integral_Phi

/-- info: 'TDLean.Spectral.CVonMangoldtIntegral.neg_logDeriv_eq_mellin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtIntegral.neg_logDeriv_eq_mellin

/-- info: 'TDLean.Spectral.CharOrthogonality.char_orthogonality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharOrthogonality.char_orthogonality

/-- info: 'TDLean.Spectral.CharOrthogonality.char_orthogonality_pair' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharOrthogonality.char_orthogonality_pair

/-- info: 'TDLean.Spectral.CharOrthogonality.sum_dchar_eq_sum_characters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharOrthogonality.sum_dchar_eq_sum_characters

/-- info: 'TDLean.Spectral.CharOrthogonality.char_select' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharOrthogonality.char_select

/-- info: 'TDLean.Spectral.FourierKernelRep.kernel_representation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierKernelRep.kernel_representation

/-- info: 'TDLean.Spectral.FourierKernelRep.single_mode' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierKernelRep.single_mode

/-- info: 'TDLean.Spectral.FourierKernelRep.kernel_representation_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierKernelRep.kernel_representation_integral

/-- info: 'TDLean.Spectral.FourierKernelRep.kernel_representation_DK' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierKernelRep.kernel_representation_DK

/-- info: 'TDLean.Spectral.GaussSum.gauss_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSum.gauss_abs

/-- info: 'TDLean.Spectral.GaussSum.gauss_sum_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSum.gauss_sum_abs

/-- info: 'TDLean.Spectral.GaussSum.gauss_eq_gaussSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSum.gauss_eq_gaussSum

/-- info: 'TDLean.Spectral.GaussSum.gaussSum_mul_conj_eq_card' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSum.gaussSum_mul_conj_eq_card

/-- info: 'TDLean.Spectral.GaussSum.gauss_principal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSum.gauss_principal

/-- info: 'TDLean.Spectral.LnLnLimits.lnln_over_ln_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLnLimits.lnln_over_ln_cv0

/-- info: 'TDLean.Spectral.LnLnLimits.cv_infty_sqrt_ln' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLnLimits.cv_infty_sqrt_ln

/-- info: 'TDLean.Spectral.LnLnLimits.inv_sqrt_ln_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLnLimits.inv_sqrt_ln_cv0

/-- info: 'TDLean.Spectral.LnLnLimits.loglog_div_log_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLnLimits.loglog_div_log_tendsto

/-- info: 'TDLean.Spectral.MertensTailBound.HigherPPTailBounded_proof' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailBound.HigherPPTailBounded_proof

/-- info: 'TDLean.Spectral.MertensTailBound.mertens_first_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailBound.mertens_first_prime

/-- info: 'TDLean.Spectral.MertensTailBound.innerW_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailBound.innerW_le

/-- info: 'TDLean.Spectral.MertensTailBound.is_ppp_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailBound.is_ppp_iff

/-- info: 'TDLean.Spectral.SelbergMainTerm.A_estimate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergMainTerm.A_estimate

/-- info: 'TDLean.Spectral.SelbergMainTerm.lam2_sum_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergMainTerm.lam2_sum_bound

/-- info: 'TDLean.Spectral.SelbergMainTerm.lam2_sum_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergMainTerm.lam2_sum_bound_sharp

/-- info: 'TDLean.Spectral.SelbergMainTerm.lam2_sum_bound_arith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergMainTerm.lam2_sum_bound_arith

/-- info: 'TDLean.Spectral.SelbergMainTerm.selberg_summatory_rocq_route' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergMainTerm.selberg_summatory_rocq_route

/-- info: 'TDLean.Spectral.SelfPowerDynamics.self_power_dynamics' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerDynamics.self_power_dynamics

/-- info: 'TDLean.Spectral.SelfPowerDynamics.selfpow_fixed_orderOf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerDynamics.selfpow_fixed_orderOf

/-- info: 'TDLean.Spectral.SelfPowerDynamics.orbit_isPeriodicPt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerDynamics.orbit_isPeriodicPt

/-- info: 'TDLean.Spectral.SelfPowerDynamics.orbit_dlog_step' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerDynamics.orbit_dlog_step

/-- info: 'TDLean.Spectral.ThetaLimit.theta_asymp_of_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaLimit.theta_asymp_of_psi

/-- info: 'TDLean.Spectral.ThetaLimit.theta_asymp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaLimit.theta_asymp

/-- info: 'TDLean.Spectral.ThetaLimit.theta_asymp_of_psi_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaLimit.theta_asymp_of_psi_coq

/-- info: 'TDLean.Spectral.ThetaLimit.psi_theta_diff_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaLimit.psi_theta_diff_cv0

