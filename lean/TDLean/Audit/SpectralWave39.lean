/-
  TDLean.Audit.SpectralWave39 -- axiom guards for: Spectral theory -- wave 39 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta18Value
import TDLean.Spectral.CPeelAtCentre
import TDLean.Spectral.CRectNoZero
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.PNTUnconditional
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.TauberianSqueeze
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.ZetaNeg9

/-! ### Spectral theory -- wave 39 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta18Value.zeta_cont_18' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18Value.zeta_cont_18

/-- info: 'TDLean.Spectral.BaselZeta18Value.zpart18_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18Value.zpart18_cv

/-- info: 'TDLean.Spectral.BaselZeta18Value.hasSum_zterm18' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18Value.hasSum_zterm18

/-- info: 'TDLean.Spectral.BaselZeta18Value.zetaCont_eighteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18Value.zetaCont_eighteen

/-- info: 'TDLean.Spectral.CPeelAtCentre.peel_count_at_centre' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelAtCentre.peel_count_at_centre

/-- info: 'TDLean.Spectral.CPeelAtCentre.peel_count_at_centre'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelAtCentre.peel_count_at_centre'

/-- info: 'TDLean.Spectral.CPeelAtCentre.ptcont_at_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelAtCentre.ptcont_at_iff

/-- info: 'TDLean.Spectral.CRectNoZero.rect_no_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectNoZero.rect_no_zero

/-- info: 'TDLean.Spectral.CRectNoZero.rect_no_zero'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectNoZero.rect_no_zero'

/-- info: 'TDLean.Spectral.CRectNoZero.rect_complete' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectNoZero.rect_complete

/-- info: 'TDLean.Spectral.CRectNoZero.rect_turn_deform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectNoZero.rect_turn_deform

/-- info: 'TDLean.Spectral.CRectNoZero.rect_split_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectNoZero.rect_split_filter

/-- info: 'TDLean.Spectral.ZetaNeg9.zeta_ext_neg9' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg9.zeta_ext_neg9

/-- info: 'TDLean.Spectral.ZetaNeg9.zetaFE_neg9' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg9.zetaFE_neg9

/-- info: 'TDLean.Spectral.ZetaNeg9.zeta_ext_neg9_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg9.zeta_ext_neg9_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg9.GamH_neg_9half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg9.GamH_neg_9half_Gamma

/-- info: 'TDLean.Spectral.GammaC.GammaC_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaC.GammaC_entire

/-- info: 'TDLean.Spectral.GammaC.GammaC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaC.GammaC_agree

/-- info: 'TDLean.Spectral.GammaC.GammaC_eq_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaC.GammaC_eq_Gamma

/-- info: 'TDLean.Spectral.GammaCWeierstrass.Pc_agree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCWeierstrass.Pc_agree

/-- info: 'TDLean.Spectral.GammaCWeierstrass.Wc_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCWeierstrass.Wc_spec

/-- info: 'TDLean.Spectral.GammaCWeierstrass.Pc_eq_inv_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCWeierstrass.Pc_eq_inv_Gamma

/-- info: 'TDLean.Spectral.GammaCWeierstrass.GammaC_mul_Pc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCWeierstrass.GammaC_mul_Pc

/-- info: 'TDLean.Spectral.GammaCWeierstrass.weierstrass_tendsto_complex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCWeierstrass.weierstrass_tendsto_complex

/-- info: 'TDLean.Spectral.PNTUnconditional.pnt_of_self_improve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTUnconditional.pnt_of_self_improve

/-- info: 'TDLean.Spectral.PNTUnconditional.self_improve_hyp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTUnconditional.self_improve_hyp

/-- info: 'TDLean.Spectral.PNTUnconditional.self_improve_hyp_iff_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTUnconditional.self_improve_hyp_iff_psi

/-- info: 'TDLean.Spectral.PNTUnconditional.pnt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTUnconditional.pnt

/-- info: 'TDLean.Spectral.PNTUnconditional.pnt_PNT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTUnconditional.pnt_PNT

/-- info: 'TDLean.Spectral.SelbergDip.dip_avg_below' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDip.dip_avg_below

/-- info: 'TDLean.Spectral.SelbergDip.dip_hyps_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDip.dip_hyps_inconsistent

/-- info: 'TDLean.Spectral.SelbergDip.dip_scales_iff_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDip.dip_scales_iff_pos

/-- info: 'TDLean.Spectral.SelbergDip.dip_avg_below_of_dip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDip.dip_avg_below_of_dip

/-- info: 'TDLean.Spectral.TauberianSqueeze.pnt_of_tint_cauchy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianSqueeze.pnt_of_tint_cauchy

/-- info: 'TDLean.Spectral.TauberianSqueeze.tint_cauchy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianSqueeze.tint_cauchy

/-- info: 'TDLean.Spectral.TauberianSqueeze.tint_integral_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianSqueeze.tint_integral_tendsto

/-- info: 'TDLean.Spectral.TauberianSqueeze.tauberian_squeeze' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianSqueeze.tauberian_squeeze

/-- info: 'TDLean.Spectral.TauberianSqueeze.pnt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianSqueeze.pnt

/-- info: 'TDLean.Spectral.XiZeroCount.xi_zero_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroCount.xi_zero_count

/-- info: 'TDLean.Spectral.XiZeroCount.xi_zeros_ncard_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroCount.xi_zeros_ncard_le

/-- info: 'TDLean.Spectral.XiZeroCount.xi_six_zeros' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroCount.xi_six_zeros

/-- info: 'TDLean.Spectral.XiZeroCount.xi_zeros_ncard_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroCount.xi_zeros_ncard_bounds

