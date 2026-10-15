/-
  TDLean.Audit.SpectralWave37 -- axiom guards for: Spectral theory -- wave 37 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta14Value
import TDLean.Spectral.CArgPrincipleFilter
import TDLean.Spectral.CRectTurning
import TDLean.Spectral.CWalk
import TDLean.Spectral.CZeroFree
import TDLean.Spectral.GammaGaussLimit
import TDLean.Spectral.GammaNearC
import TDLean.Spectral.PNTConditional
import TDLean.Spectral.ZetaNeg5

/-! ### Spectral theory -- wave 37 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta14Value.zeta_cont_14' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Value.zeta_cont_14

/-- info: 'TDLean.Spectral.BaselZeta14Value.zpart14_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Value.zpart14_cv

/-- info: 'TDLean.Spectral.BaselZeta14Value.zpart14_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Value.zpart14_bounds

/-- info: 'TDLean.Spectral.BaselZeta14Value.hasSum_zterm14' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Value.hasSum_zterm14

/-- info: 'TDLean.Spectral.BaselZeta14Value.zetaCont_fourteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Value.zetaCont_fourteen

/-- info: 'TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_filter

/-- info: 'TDLean.Spectral.CArgPrincipleFilter.lsum_rect_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleFilter.lsum_rect_filter

/-- info: 'TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_filter_logDeriv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_filter_logDeriv

/-- info: 'TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_of_filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleFilter.arg_principle_rect_of_filter

/-- info: 'TDLean.Spectral.CArgPrincipleFilter.filter_two_poles' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleFilter.filter_two_poles

/-- info: 'TDLean.Spectral.CRectTurning.edge_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectTurning.edge_int

/-- info: 'TDLean.Spectral.CRectTurning.rect_turning_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectTurning.rect_turning_count

/-- info: 'TDLean.Spectral.CRectTurning.eturn_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectTurning.eturn_eq_integral

/-- info: 'TDLean.Spectral.CRectTurning.eturn_coe_angle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectTurning.eturn_coe_angle

/-- info: 'TDLean.Spectral.CRectTurning.rect_turning_count_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectTurning.rect_turning_count_filter

/-- info: 'TDLean.Spectral.CWalk.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWalk.reach

/-- info: 'TDLean.Spectral.CWalk.walk_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWalk.walk_to

/-- info: 'TDLean.Spectral.CWalk.walk_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWalk.walk_step

/-- info: 'TDLean.Spectral.CWalk.reach_of_real_interval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWalk.reach_of_real_interval

/-- info: 'TDLean.Spectral.CZeroFree.cofactor_zero_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFree.cofactor_zero_free

/-- info: 'TDLean.Spectral.CZeroFree.cofactor_zero_free_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFree.cofactor_zero_free_iff

/-- info: 'TDLean.Spectral.CZeroFree.cofactor_zero_free'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFree.cofactor_zero_free'

/-- info: 'TDLean.Spectral.CZeroFree.bounded_has_max' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroFree.bounded_has_max

/-- info: 'TDLean.Spectral.GammaGaussLimit.gauss_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussLimit.gauss_limit

/-- info: 'TDLean.Spectral.GammaGaussLimit.gauss_limit_fact' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussLimit.gauss_limit_fact

/-- info: 'TDLean.Spectral.GammaGaussLimit.betaI_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussLimit.betaI_eq

/-- info: 'TDLean.Spectral.GammaGaussLimit.betaI_eq_GammaSeq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussLimit.betaI_eq_GammaSeq

/-- info: 'TDLean.Spectral.GammaGaussLimit.upper_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussLimit.upper_bound

/-- info: 'TDLean.Spectral.GammaNearC.gnearC_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearC.gnearC_spec

/-- info: 'TDLean.Spectral.GammaNearC.gnearC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearC.gnearC_agree

/-- info: 'TDLean.Spectral.GammaNearC.Cmod_gnkC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearC.Cmod_gnkC

/-- info: 'TDLean.Spectral.GammaNearC.gnearC_add_gtailC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaNearC.gnearC_add_gtailC

/-- info: 'TDLean.Spectral.PNTConditional.pi_asymp_of_theta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTConditional.pi_asymp_of_theta

/-- info: 'TDLean.Spectral.PNTConditional.pi_asymp_of_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTConditional.pi_asymp_of_psi

/-- info: 'TDLean.Spectral.PNTConditional.pi_asymp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTConditional.pi_asymp

/-- info: 'TDLean.Spectral.PNTConditional.pi_asymp_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTConditional.pi_asymp_PNT

/-- info: 'TDLean.Spectral.ZetaNeg5.zeta_ext_neg5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg5.zeta_ext_neg5

/-- info: 'TDLean.Spectral.ZetaNeg5.zetaFE_neg5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg5.zetaFE_neg5

/-- info: 'TDLean.Spectral.ZetaNeg5.zeta_ext_neg5_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg5.zeta_ext_neg5_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg5.GamH_neg_5half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg5.GamH_neg_5half_Gamma

