/-
  TDLean.Audit.SpectralWave38 -- axiom guards for: Spectral theory -- wave 38 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta16Value
import TDLean.Spectral.CRectStretch
import TDLean.Spectral.CZeroFreeGen
import TDLean.Spectral.GammaNearCHolo
import TDLean.Spectral.GammaWeierstrass
import TDLean.Spectral.JensenCountComplete
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.ZetaNeg7

/-! ### Spectral theory -- wave 38 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta16Value.zeta_cont_16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16Value.zeta_cont_16

/-- info: 'TDLean.Spectral.BaselZeta16Value.zpart16_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16Value.zpart16_cv

/-- info: 'TDLean.Spectral.BaselZeta16Value.zetaCont_sixteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16Value.zetaCont_sixteen

/-- info: 'TDLean.Spectral.BaselZeta16Value.hasSum_zterm16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16Value.hasSum_zterm16

/-- info: 'TDLean.Spectral.CRectStretch.rect_no_winding' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectStretch.rect_no_winding

/-- info: 'TDLean.Spectral.CRectStretch.rect_empty_list' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectStretch.rect_empty_list

/-- info: 'TDLean.Spectral.CRectStretch.rect_turn_stretch' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectStretch.rect_turn_stretch

/-- info: 'TDLean.Spectral.CRectStretch.rect_no_inside_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectStretch.rect_no_inside_filter

/-- info: 'TDLean.Spectral.CRectStretch.exp_box_turning_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectStretch.exp_box_turning_zero

/-- info: 'TDLean.Spectral.ZetaNeg7.zeta_ext_neg7' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg7.zeta_ext_neg7

/-- info: 'TDLean.Spectral.ZetaNeg7.zetaFE_neg7' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg7.zetaFE_neg7

/-- info: 'TDLean.Spectral.ZetaNeg7.zeta_ext_neg7_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg7.zeta_ext_neg7_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg7.GamH_neg_7half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg7.GamH_neg_7half_Gamma

/-- info: 'TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen

/-- info: 'TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen_iff

/-- info: 'TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFreeGen.cofactor_zero_free_gen'

/-- info: 'TDLean.Spectral.CZeroFreeGen.PeelLenG_quarter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFreeGen.PeelLenG_quarter

/-- info: 'TDLean.Spectral.GammaNearCHolo.gnearC_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearCHolo.gnearC_entire

/-- info: 'TDLean.Spectral.GammaNearCHolo.Cmod_remGnC_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearCHolo.Cmod_remGnC_le

/-- info: 'TDLean.Spectral.GammaNearCHolo.gnearC_deriv_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearCHolo.gnearC_deriv_bound

/-- info: 'TDLean.Spectral.GammaNearCHolo.hasDerivAt_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearCHolo.hasDerivAt_Gamma

/-- info: 'TDLean.Spectral.GammaNearCHolo.differentiableOn_gnearC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearCHolo.differentiableOn_gnearC

/-- info: 'TDLean.Spectral.GammaWeierstrass.real_weierstrass' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaWeierstrass.real_weierstrass

/-- info: 'TDLean.Spectral.GammaWeierstrass.Gam_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaWeierstrass.Gam_pos

/-- info: 'TDLean.Spectral.GammaWeierstrass.Pval_eq_inv_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaWeierstrass.Pval_eq_inv_Gamma

/-- info: 'TDLean.Spectral.GammaWeierstrass.weierstrass_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaWeierstrass.weierstrass_tendsto

/-- info: 'TDLean.Spectral.GammaWeierstrass.GtimesRecip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaWeierstrass.GtimesRecip

/-- info: 'TDLean.Spectral.JensenCountComplete.jensen_count_complete' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountComplete.jensen_count_complete

/-- info: 'TDLean.Spectral.JensenCountComplete.jensen_count_complete_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountComplete.jensen_count_complete_iff

/-- info: 'TDLean.Spectral.JensenCountComplete.zeros_ncard_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountComplete.zeros_ncard_le

/-- info: 'TDLean.Spectral.JensenCountComplete.jensen_count_complete_circleAverage' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountComplete.jensen_count_complete_circleAverage

/-- info: 'TDLean.Spectral.PsiAsymp.psi_asymp_of_avg_below' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiAsymp.psi_asymp_of_avg_below

/-- info: 'TDLean.Spectral.PsiAsymp.pnt_of_avg_below' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiAsymp.pnt_of_avg_below

/-- info: 'TDLean.Spectral.PsiAsymp.not_avg_below_hyp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiAsymp.not_avg_below_hyp

/-- info: 'TDLean.Spectral.PsiAsymp.psi_asymp_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiAsymp.psi_asymp_iff

/-- info: 'TDLean.Spectral.PsiAsymp.pnt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiAsymp.pnt

