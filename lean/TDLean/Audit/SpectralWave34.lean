/-
  TDLean.Audit.SpectralWave34 -- axiom guards for: Spectral theory -- wave 34 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta8Value
import TDLean.Spectral.CBorelBound
import TDLean.Spectral.CDerivGlobal
import TDLean.Spectral.CIdentityReal
import TDLean.Spectral.CIdentityZeroDom
import TDLean.Spectral.CMorera
import TDLean.Spectral.CZeroFactorDisk
import TDLean.Spectral.ExplicitFormulaRegionResidue
import TDLean.Spectral.JensenMultiZeroDisk
import TDLean.Spectral.NewmanIdentity
import TDLean.Spectral.PerronPsi
import TDLean.Spectral.WeylFunction
import TDLean.Spectral.WeylHerglotz
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.ZetaEncloseS
import TDLean.Spectral.ZetaPoleCancel2
import TDLean.Spectral.ZetaTrivialZeros
import TDLean.Spectral.ZetaValues
import TDLean.Spectral.ZetaZero

/-! ### Spectral theory -- wave 34 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta8Value.zeta_cont_8' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8Value.zeta_cont_8

/-- info: 'TDLean.Spectral.BaselZeta8Value.zpart8_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8Value.zpart8_cv

/-- info: 'TDLean.Spectral.BaselZeta8Value.zpart8_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8Value.zpart8_bounds

/-- info: 'TDLean.Spectral.BaselZeta8Value.zetaCont_eight' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8Value.zetaCont_eight

/-- info: 'TDLean.Spectral.CBorelBound.second_deriv_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBorelBound.second_deriv_bound

/-- info: 'TDLean.Spectral.CBorelBound.second_deriv_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBorelBound.second_deriv_bound_sharp

/-- info: 'TDLean.Spectral.CBorelBound.BorelCaratheodory_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBorelBound.BorelCaratheodory_holds

/-- info: 'TDLean.Spectral.CBorelBound.affine_of_re_le_subquad' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBorelBound.affine_of_re_le_subquad

/-- info: 'TDLean.Spectral.CBorelBound.order_one_step_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBorelBound.order_one_step_uncond

/-- info: 'TDLean.Spectral.CDerivGlobal.Fderiv_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivGlobal.Fderiv_spec

/-- info: 'TDLean.Spectral.CDerivGlobal.Fderiv_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivGlobal.Fderiv_holo

/-- info: 'TDLean.Spectral.CDerivGlobal.Fderiv_eq_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivGlobal.Fderiv_eq_deriv

/-- info: 'TDLean.Spectral.CDerivGlobal.Fderiv_fixed' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivGlobal.Fderiv_fixed

/-- info: 'TDLean.Spectral.CIdentityReal.identity_on_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityReal.identity_on_disk

/-- info: 'TDLean.Spectral.CIdentityReal.chain_vanishes_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityReal.chain_vanishes_real

/-- info: 'TDLean.Spectral.CIdentityReal.eq_zero_of_eq_zero_on_real_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityReal.eq_zero_of_eq_zero_on_real_interval

/-- info: 'TDLean.Spectral.CIdentityZeroDom.identity_at_zero_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZeroDom.identity_at_zero_D

/-- info: 'TDLean.Spectral.CIdentityZeroDom.A_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZeroDom.A_zero

/-- info: 'TDLean.Spectral.CIdentityZeroDom.identity_at_zero_ball' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityZeroDom.identity_at_zero_ball

/-- info: 'TDLean.Spectral.CMorera.Cintf_unif_limit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMorera.Cintf_unif_limit

/-- info: 'TDLean.Spectral.CMorera.MPrim_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMorera.MPrim_deriv

/-- info: 'TDLean.Spectral.CMorera.tri_int_unif_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMorera.tri_int_unif_limit

/-- info: 'TDLean.Spectral.CMorera.unif_limit_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMorera.unif_limit_holo

/-- info: 'TDLean.Spectral.CMorera.unif_limit_holo_ball' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMorera.unif_limit_holo_ball

/-- info: 'TDLean.Spectral.CZeroFactorDisk.zero_factor_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFactorDisk.zero_factor_disk

/-- info: 'TDLean.Spectral.CZeroFactorDisk.zero_factor_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFactorDisk.zero_factor_open

/-- info: 'TDLean.Spectral.CZeroFactorDisk.continuous_dslope_of_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFactorDisk.continuous_dslope_of_zero

/-- info: 'TDLean.Spectral.ExplicitFormulaRegionResidue.rect_cauchy_region' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaRegionResidue.rect_cauchy_region

/-- info: 'TDLean.Spectral.ExplicitFormulaRegionResidue.residue_theorem_1pole_region' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaRegionResidue.residue_theorem_1pole_region

/-- info: 'TDLean.Spectral.ExplicitFormulaRegionResidue.residue_theorem_1pole_region_cpow' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaRegionResidue.residue_theorem_1pole_region_cpow

/-- info: 'TDLean.Spectral.JensenMultiZeroDisk.jensen_multi_zero_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZeroDisk.jensen_multi_zero_D

/-- info: 'TDLean.Spectral.JensenMultiZeroDisk.integral_log_norm_multi_zero_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZeroDisk.integral_log_norm_multi_zero_disk

/-- info: 'TDLean.Spectral.JensenMultiZeroDisk.circleAverage_log_norm_multi_zero_disk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenMultiZeroDisk.circleAverage_log_norm_multi_zero_disk

/-- info: 'TDLean.Spectral.NewmanIdentity.newman_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanIdentity.newman_identity

/-- info: 'TDLean.Spectral.NewmanIdentity.OneSum_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanIdentity.OneSum_cv

/-- info: 'TDLean.Spectral.NewmanIdentity.StepSum_sub_OneSum_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanIdentity.StepSum_sub_OneSum_eq

/-- info: 'TDLean.Spectral.NewmanIdentity.newman_identity_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanIdentity.newman_identity_neg_logDeriv

/-- info: 'TDLean.Spectral.PerronPsi.gterm_bd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPsi.gterm_bd

/-- info: 'TDLean.Spectral.PerronPsi.perron_psi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPsi.perron_psi

/-- info: 'TDLean.Spectral.PerronPsi.perron_psi_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPsi.perron_psi_integral

/-- info: 'TDLean.Spectral.PerronPsi.perron_psi_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPsi.perron_psi_logDeriv

/-- info: 'TDLean.Spectral.WeylFunction.zeros_are_Dirichlet_phase' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylFunction.zeros_are_Dirichlet_phase

/-- info: 'TDLean.Spectral.WeylFunction.Smat_eq_ite' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylFunction.Smat_eq_ite

/-- info: 'TDLean.Spectral.WeylFunction.Wxi_eq_Zline' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylFunction.Wxi_eq_Zline

/-- info: 'TDLean.Spectral.WeylFunction.exists_Dirichlet_phase' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylFunction.exists_Dirichlet_phase

/-- info: 'TDLean.Spectral.WeylHerglotz.cayley_herglotz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylHerglotz.cayley_herglotz

/-- info: 'TDLean.Spectral.WeylHerglotz.cayley_herglotz_lower'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylHerglotz.cayley_herglotz_lower'

/-- info: 'TDLean.Spectral.WeylHerglotz.phase_ordinate_bijection' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylHerglotz.phase_ordinate_bijection

/-- info: 'TDLean.Spectral.WeylHerglotz.upperDiscEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylHerglotz.upperDiscEquiv

/-- info: 'TDLean.Spectral.XirSignChange.xir_15_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignChange.xir_15_neg

/-- info: 'TDLean.Spectral.XirSignChange.xir_14_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignChange.xir_14_pos

/-- info: 'TDLean.Spectral.XirSignChange.xir_zero_14_15' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignChange.xir_zero_14_15

/-- info: 'TDLean.Spectral.XirSignChange.zetaCont_zero_14_15' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignChange.zetaCont_zero_14_15

/-- info: 'TDLean.Spectral.XirSignChange.Issum_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignChange.Issum_sound

/-- info: 'TDLean.Spectral.ZetaEncloseS.IzetaS_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEncloseS.IzetaS_sound

/-- info: 'TDLean.Spectral.ZetaEncloseS.tail_le_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEncloseS.tail_le_S

/-- info: 'TDLean.Spectral.ZetaEncloseS.IzetaS_sound_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEncloseS.IzetaS_sound_zetaCont

/-- info: 'TDLean.Spectral.ZetaEncloseS.zetaCont_two_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEncloseS.zetaCont_two_enclosure

/-- info: 'TDLean.Spectral.ZetaPoleCancel2.BderivT_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel2.BderivT_holo

/-- info: 'TDLean.Spectral.ZetaPoleCancel2.phi_minusT_holo_near1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel2.phi_minusT_holo_near1

/-- info: 'TDLean.Spectral.ZetaPoleCancel2.phi_minusT_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel2.phi_minusT_eq

/-- info: 'TDLean.Spectral.ZetaPoleCancel2.PhiMinusT_eq_poleCancel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel2.PhiMinusT_eq_poleCancel

/-- info: 'TDLean.Spectral.ZetaPoleCancel2.PhiMinusT_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel2.PhiMinusT_one

/-- info: 'TDLean.Spectral.ZetaTrivialZeros.zeta_ext_trivial_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrivialZeros.zeta_ext_trivial_zero

/-- info: 'TDLean.Spectral.ZetaTrivialZeros.zeta_ext_trivial_zero_genuine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrivialZeros.zeta_ext_trivial_zero_genuine

/-- info: 'TDLean.Spectral.ZetaTrivialZeros.trivial_zeros_only' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrivialZeros.trivial_zeros_only

/-- info: 'TDLean.Spectral.ZetaTrivialZeros.zeta_ext_zero_convention' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrivialZeros.zeta_ext_zero_convention

/-- info: 'TDLean.Spectral.ZetaValues.zeta_cont_2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaValues.zeta_cont_2

/-- info: 'TDLean.Spectral.ZetaValues.zeta_neg1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaValues.zeta_neg1

/-- info: 'TDLean.Spectral.ZetaValues.zeta_ext_neg1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaValues.zeta_ext_neg1

/-- info: 'TDLean.Spectral.ZetaValues.zetaFE_neg1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaValues.zetaFE_neg1

/-- info: 'TDLean.Spectral.ZetaValues.zetaFE_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaValues.zetaFE_two

/-- info: 'TDLean.Spectral.ZetaZero.zeta_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZero.zeta_zero

/-- info: 'TDLean.Spectral.ZetaZero.zeta_zero_uncond' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZero.zeta_zero_uncond

/-- info: 'TDLean.Spectral.ZetaZero.tendsto_zetaFE_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZero.tendsto_zetaFE_zero

/-- info: 'TDLean.Spectral.ZetaZero.differentiableAt_zetaReg_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZero.differentiableAt_zetaReg_zero

/-- info: 'TDLean.Spectral.ZetaZero.zeta_ext_not_continuousAt_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZero.zeta_ext_not_continuousAt_zero

