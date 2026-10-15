/-
  TDLean.Audit.SpectralWave44 -- axiom guards for: Spectral theory -- wave 44 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEfacLower
import TDLean.Spectral.CLPrincipalLogDeriv
import TDLean.Spectral.CSpecDet
import TDLean.Spectral.CritLineZeroCollapse
import TDLean.Spectral.ExplicitFormulaDigamma
import TDLean.Spectral.LFunOne
import TDLean.Spectral.XiFiniteSubQuad
import TDLean.Spectral.XiHadamardUnif
import TDLean.Spectral.XiProdFactor
import TDLean.Spectral.XirSignZ
import TDLean.Spectral.ZetaNeg19
import TDLean.Spectral.ZetaOpenStrip
import TDLean.Spectral.ZetaStripConfinement

/-! ### Spectral theory -- wave 44 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEfacLower.Efac_lower_far' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEfacLower.Efac_lower_far

/-- info: 'TDLean.Spectral.CEfacLower.Efac_lower_near' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEfacLower.Efac_lower_near

/-- info: 'TDLean.Spectral.CEfacLower.hadProd_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEfacLower.hadProd_lower

/-- info: 'TDLean.Spectral.CEfacLower.hadProd_ne_zero_of_small' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEfacLower.hadProd_ne_zero_of_small

/-- info: 'TDLean.Spectral.CSpecDet.Efac_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSpecDet.Efac_deriv

/-- info: 'TDLean.Spectral.CSpecDet.Pprod_logderiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSpecDet.Pprod_logderiv

/-- info: 'TDLean.Spectral.CSpecDet.logDeriv_Pprod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSpecDet.logDeriv_Pprod

/-- info: 'TDLean.Spectral.CSpecDet.hadProd_logDeriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSpecDet.hadProd_logDeriv

/-- info: 'TDLean.Spectral.CLPrincipalLogDeriv.L0_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipalLogDeriv.L0_series

/-- info: 'TDLean.Spectral.CLPrincipalLogDeriv.phi_L0_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipalLogDeriv.phi_L0_eq

/-- info: 'TDLean.Spectral.CLPrincipalLogDeriv.pchi0_val' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipalLogDeriv.pchi0_val

/-- info: 'TDLean.Spectral.CLPrincipalLogDeriv.Phichi_zero_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipalLogDeriv.Phichi_zero_eq

/-- info: 'TDLean.Spectral.CLPrincipalLogDeriv.Phichi_zero_eq_logDeriv_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipalLogDeriv.Phichi_zero_eq_logDeriv_zeta

/-- info: 'TDLean.Spectral.LFunOne.LFun_at_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LFunOne.LFun_at_one

/-- info: 'TDLean.Spectral.LFunOne.LFun_at_one_coq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LFunOne.LFun_at_one_coq

/-- info: 'TDLean.Spectral.LFunOne.LFun_one_nonzero_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LFunOne.LFun_one_nonzero_all

/-- info: 'TDLean.Spectral.LFunOne.dirichletCharacter_one_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LFunOne.dirichletCharacter_one_ne_zero

/-- info: 'TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_zero_collapse' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_zero_collapse

/-- info: 'TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_mirror_collapse' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_mirror_collapse

/-- info: 'TDLean.Spectral.CritLineZeroCollapse.zero_collapse_14_15' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CritLineZeroCollapse.zero_collapse_14_15

/-- info: 'TDLean.Spectral.CritLineZeroCollapse.three_zero_collapses' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CritLineZeroCollapse.three_zero_collapses

/-- info: 'TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_zeta_eta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CritLineZeroCollapse.crit_sign_change_gives_zeta_eta

/-- info: 'TDLean.Spectral.ExplicitFormulaDigamma.gammahalf_deriv_logform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaDigamma.gammahalf_deriv_logform

/-- info: 'TDLean.Spectral.ExplicitFormulaDigamma.digamma_eq_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaDigamma.digamma_eq_logDeriv

/-- info: 'TDLean.Spectral.ExplicitFormulaDigamma.logDeriv_Gamma_half' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaDigamma.logDeriv_Gamma_half

/-- info: 'TDLean.Spectral.ExplicitFormulaDigamma.Gamma_half_deriv_logform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaDigamma.Gamma_half_deriv_logform

/-- info: 'TDLean.Spectral.ZetaOpenStrip.XiC_zeros_in_open_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaOpenStrip.XiC_zeros_in_open_strip

/-- info: 'TDLean.Spectral.ZetaOpenStrip.BfnT_nonzero_ge1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaOpenStrip.BfnT_nonzero_ge1

/-- info: 'TDLean.Spectral.ZetaOpenStrip.XiC_nonzero_ge1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaOpenStrip.XiC_nonzero_ge1

/-- info: 'TDLean.Spectral.ZetaOpenStrip.xi_zero_iff_zetaCont_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaOpenStrip.xi_zero_iff_zetaCont_strip

/-- info: 'TDLean.Spectral.ZetaStripConfinement.XiC_zeros_in_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripConfinement.XiC_zeros_in_strip

/-- info: 'TDLean.Spectral.ZetaStripConfinement.XiC_nonzero_gt1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripConfinement.XiC_nonzero_gt1

/-- info: 'TDLean.Spectral.ZetaStripConfinement.LambdaC_completion_complex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripConfinement.LambdaC_completion_complex

/-- info: 'TDLean.Spectral.ZetaStripConfinement.LambdaC_completion_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripConfinement.LambdaC_completion_strip

/-- info: 'TDLean.Spectral.XiFiniteSubQuad.xi_finite_subquadlog' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteSubQuad.xi_finite_subquadlog

/-- info: 'TDLean.Spectral.XiFiniteSubQuad.cofactor_subQuadLog' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteSubQuad.cofactor_subQuadLog

/-- info: 'TDLean.Spectral.XiFiniteSubQuad.not_xi_finite_subquadlog_conclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteSubQuad.not_xi_finite_subquadlog_conclusion

/-- info: 'TDLean.Spectral.XiFiniteSubQuad.xi_subQuadLog' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiFiniteSubQuad.xi_subQuadLog

/-- info: 'TDLean.Spectral.XiHadamardUnif.hadamard_prod_unif' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUnif.hadamard_prod_unif

/-- info: 'TDLean.Spectral.XiHadamardUnif.hadamard_prod_unif_inst' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUnif.hadamard_prod_unif_inst

/-- info: 'TDLean.Spectral.XiHadamardUnif.hadProd_tendstoUniformlyOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUnif.hadProd_tendstoUniformlyOn

/-- info: 'TDLean.Spectral.XiHadamardUnif.shift_invsq_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardUnif.shift_invsq_tail

/-- info: 'TDLean.Spectral.XiProdFactor.xi_prod_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdFactor.xi_prod_factor

/-- info: 'TDLean.Spectral.XiProdFactor.prodfac_Wlist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdFactor.prodfac_Wlist

/-- info: 'TDLean.Spectral.XiProdFactor.xi_hadamard' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdFactor.xi_hadamard

/-- info: 'TDLean.Spectral.XiProdFactor.cofactor_exp_affine' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdFactor.cofactor_exp_affine

/-- info: 'TDLean.Spectral.XiProdFactor.xi_hadamard_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdFactor.xi_hadamard_exists

/-- info: 'TDLean.Spectral.XirSignZ.xir_sign_Z' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignZ.xir_sign_Z

/-- info: 'TDLean.Spectral.XirSignZ.xir_pos_iff_Z_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignZ.xir_pos_iff_Z_neg

/-- info: 'TDLean.Spectral.XirSignZ.Amod_closed_form' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignZ.Amod_closed_form

/-- info: 'TDLean.Spectral.XirSignZ.abs_Zfun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignZ.abs_Zfun

/-- info: 'TDLean.Spectral.XirSignZ.Zfun_14_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XirSignZ.Zfun_14_neg

/-- info: 'TDLean.Spectral.ZetaNeg19.zeta_ext_neg19' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg19.zeta_ext_neg19

/-- info: 'TDLean.Spectral.ZetaNeg19.zeta_ext_neg19_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg19.zeta_ext_neg19_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg19.zetaFE_neg19' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg19.zetaFE_neg19

/-- info: 'TDLean.Spectral.ZetaNeg19.GamH_neg_19half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg19.GamH_neg_19half_Gamma

