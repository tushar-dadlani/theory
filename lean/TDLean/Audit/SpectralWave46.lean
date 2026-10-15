/-
  TDLean.Audit.SpectralWave46 -- axiom guards for: Spectral theory -- wave 46 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CLPhiUniform
import TDLean.Spectral.DepthBound
import TDLean.Spectral.DigammaSeries
import TDLean.Spectral.ExplicitFormulaXiLogDeriv
import TDLean.Spectral.ThetaEnclose
import TDLean.Spectral.XiHcof
import TDLean.Spectral.XiProdLower
import TDLean.Spectral.XiRmin
import TDLean.Spectral.XiTMHolo
import TDLean.Spectral.ZSign
import TDLean.Spectral.ZeroFreeOpt
import TDLean.Spectral.ZetaNTBound

/-! ### Spectral theory -- wave 46 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CLPhiUniform.Phi_bounded_upto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiUniform.Phi_bounded_upto

/-- info: 'TDLean.Spectral.CLPhiUniform.Phi_bounded_uniform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiUniform.Phi_bounded_uniform

/-- info: 'TDLean.Spectral.CLPhiUniform.Phi_bounded_uniform_nhds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiUniform.Phi_bounded_uniform_nhds

/-- info: 'TDLean.Spectral.DepthBound.depth_bounded_on_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DepthBound.depth_bounded_on_disk

/-- info: 'TDLean.Spectral.DepthBound.zero_free_substrip_on_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DepthBound.zero_free_substrip_on_disk

/-- info: 'TDLean.Spectral.DepthBound.zero_free_region_on_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DepthBound.zero_free_region_on_disk

/-- info: 'TDLean.Spectral.DepthBound.RH_iff_depth_bound_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DepthBound.RH_iff_depth_bound_zero

/-- info: 'TDLean.Spectral.DepthBound.zero_free_substrip_of_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DepthBound.zero_free_substrip_of_finite

/-- info: 'TDLean.Spectral.DigammaSeries.PcL_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaSeries.PcL_deriv

/-- info: 'TDLean.Spectral.DigammaSeries.digamma_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaSeries.digamma_series

/-- info: 'TDLean.Spectral.DigammaSeries.digamma_series_explicit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaSeries.digamma_series_explicit

/-- info: 'TDLean.Spectral.DigammaSeries.logDeriv_Gamma_eq_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaSeries.logDeriv_Gamma_eq_series

/-- info: 'TDLean.Spectral.DigammaSeries.hasSum_logDeriv_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaSeries.hasSum_logDeriv_Gamma

/-- info: 'TDLean.Spectral.ExplicitFormulaXiLogDeriv.XiC_logderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiLogDeriv.XiC_logderiv

/-- info: 'TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_XiC_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_XiC_eq

/-- info: 'TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_XiC_hadamard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_XiC_hadamard

/-- info: 'TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_zetaCont_hadamard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiLogDeriv.logDeriv_zetaCont_hadamard

/-- info: 'TDLean.Spectral.ThetaEnclose.Itheta_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaEnclose.Itheta_sound

/-- info: 'TDLean.Spectral.ThetaEnclose.chk_theta26' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaEnclose.chk_theta26

/-- info: 'TDLean.Spectral.ThetaEnclose.theta_26_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaEnclose.theta_26_bounds

/-- info: 'TDLean.Spectral.ThetaEnclose.theta_26_angle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaEnclose.theta_26_angle

/-- info: 'TDLean.Spectral.XiHcof.Hcof_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcof.Hcof_id

/-- info: 'TDLean.Spectral.XiHcof.Hcof_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcof.Hcof_ne0

/-- info: 'TDLean.Spectral.XiHcof.Hcof_cv_off' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcof.Hcof_cv_off

/-- info: 'TDLean.Spectral.XiHcof.zeroEnumG_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcof.zeroEnumG_exists

/-- info: 'TDLean.Spectral.XiHcof.Hcof_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcof.Hcof_tendsto

/-- info: 'TDLean.Spectral.XiProdLower.prod_lower_N' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLower.prod_lower_N

/-- info: 'TDLean.Spectral.XiProdLower.xi_prod_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLower.xi_prod_lower

/-- info: 'TDLean.Spectral.XiProdLower.xi_prod_lower_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLower.xi_prod_lower_circle

/-- info: 'TDLean.Spectral.XiProdLower.xi_prod_lower_hadProd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLower.xi_prod_lower_hadProd

/-- info: 'TDLean.Spectral.XiProdLower.cofactor_upper_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLower.cofactor_upper_circle

/-- info: 'TDLean.Spectral.XiRmin.rmin_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRmin.rmin_pos

/-- info: 'TDLean.Spectral.XiRmin.rmin_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRmin.rmin_le

/-- info: 'TDLean.Spectral.XiRmin.rmin_eq_norm_xiEnum_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRmin.rmin_eq_norm_xiEnum_zero

/-- info: 'TDLean.Spectral.XiRmin.rmin_eq_sInf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRmin.rmin_eq_sInf

/-- info: 'TDLean.Spectral.XiRmin.two_lt_rmin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiRmin.two_lt_rmin

/-- info: 'TDLean.Spectral.XiTMHolo.TM_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMHolo.TM_holo

/-- info: 'TDLean.Spectral.XiTMHolo.TM_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMHolo.TM_differentiable

/-- info: 'TDLean.Spectral.XiTMHolo.TM_eq_hadProd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMHolo.TM_eq_hadProd

/-- info: 'TDLean.Spectral.XiTMHolo.TM_eq_zero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMHolo.TM_eq_zero_iff

/-- info: 'TDLean.Spectral.XiTMHolo.TM_head_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMHolo.TM_head_tail

/-- info: 'TDLean.Spectral.ZSign.IZ_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZSign.IZ_sound

/-- info: 'TDLean.Spectral.ZSign.xir_neg_of_IZ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZSign.xir_neg_of_IZ

/-- info: 'TDLean.Spectral.ZSign.xir_pos_of_IZ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZSign.xir_pos_of_IZ

/-- info: 'TDLean.Spectral.ZSign.Zfun_zero_neg_IZ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZSign.Zfun_zero_neg_IZ

/-- info: 'TDLean.Spectral.ZSign.xir_zero_pos_IZ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZSign.xir_zero_pos_IZ

/-- info: 'TDLean.Spectral.ZeroFreeOpt.quartic_opt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeOpt.quartic_opt

/-- info: 'TDLean.Spectral.ZeroFreeOpt.quartic_opt_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeOpt.quartic_opt_iff

/-- info: 'TDLean.Spectral.ZeroFreeOpt.consecutive_exact' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeOpt.consecutive_exact

/-- info: 'TDLean.Spectral.ZeroFreeOpt.depth_of_region' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeOpt.depth_of_region

/-- info: 'TDLean.Spectral.ZeroFreeOpt.depth_of_quartic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeOpt.depth_of_quartic

/-- info: 'TDLean.Spectral.ZetaNTBound.zeta_N_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNTBound.zeta_N_bound

/-- info: 'TDLean.Spectral.ZetaNTBound.zeta_N_bound_k' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNTBound.zeta_N_bound_k

/-- info: 'TDLean.Spectral.ZetaNTBound.NSet_finite_ncard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNTBound.NSet_finite_ncard

/-- info: 'TDLean.Spectral.ZetaNTBound.WM_le_log' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNTBound.WM_le_log

/-- info: 'TDLean.Spectral.ZetaNTBound.NSet_ncard_le_T_log_T' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNTBound.NSet_ncard_le_T_log_T

