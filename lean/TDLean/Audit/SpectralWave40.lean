/-
  TDLean.Audit.SpectralWave40 -- axiom guards for: Spectral theory -- wave 40 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta20Value
import TDLean.Spectral.GammaCFE
import TDLean.Spectral.GammaCHolo
import TDLean.Spectral.GammaCLogSum
import TDLean.Spectral.GammaCRealAxis
import TDLean.Spectral.GammaDir
import TDLean.Spectral.SelbergDlogWeight
import TDLean.Spectral.SelbergPin
import TDLean.Spectral.SelbergSelfImprove
import TDLean.Spectral.SelbergSignedConc
import TDLean.Spectral.TintCoV
import TDLean.Spectral.XiPeelComplete
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.ZetaEMExtHolo
import TDLean.Spectral.ZetaNeg11

/-! ### Spectral theory -- wave 40 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta20Value.zeta_cont_20' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20Value.zeta_cont_20

/-- info: 'TDLean.Spectral.BaselZeta20Value.zpart20_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20Value.zpart20_cv

/-- info: 'TDLean.Spectral.BaselZeta20Value.zpart20_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20Value.zpart20_bounds

/-- info: 'TDLean.Spectral.BaselZeta20Value.zetaCont_twenty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20Value.zetaCont_twenty

/-- info: 'TDLean.Spectral.GammaCFE.GammaC_FE_holds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCFE.GammaC_FE_holds

/-- info: 'TDLean.Spectral.GammaCFE.FE_diff_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCFE.FE_diff_eq_zero

/-- info: 'TDLean.Spectral.GammaCFE.FE_diff_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCFE.FE_diff_holo

/-- info: 'TDLean.Spectral.GammaCFE.GammaC_FE_from_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCFE.GammaC_FE_from_identity

/-- info: 'TDLean.Spectral.GammaCHolo.hasDerivAt_wfac' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCHolo.hasDerivAt_wfac

/-- info: 'TDLean.Spectral.GammaCHolo.differentiable_Pprod_wcf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCHolo.differentiable_Pprod_wcf

/-- info: 'TDLean.Spectral.GammaCHolo.Wc_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCHolo.Wc_eq

/-- info: 'TDLean.Spectral.GammaCHolo.differentiable_Wc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCHolo.differentiable_Wc

/-- info: 'TDLean.Spectral.GammaCLogSum.L_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogSum.L_holo

/-- info: 'TDLean.Spectral.GammaCLogSum.Lf_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogSum.Lf_agree

/-- info: 'TDLean.Spectral.GammaCLogSum.Wc_eq_exp_Lf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogSum.Wc_eq_exp_Lf

/-- info: 'TDLean.Spectral.GammaCLogSum.inv_Gamma_eq_exp_Lf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogSum.inv_Gamma_eq_exp_Lf

/-- info: 'TDLean.Spectral.GammaCLogSum.GammaC_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogSum.GammaC_ne_zero

/-- info: 'TDLean.Spectral.GammaCRealAxis.GammaC_real_axis_anchor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCRealAxis.GammaC_real_axis_anchor

/-- info: 'TDLean.Spectral.GammaCRealAxis.GammaC_ne0_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCRealAxis.GammaC_ne0_real

/-- info: 'TDLean.Spectral.GammaCRealAxis.GammaC_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCRealAxis.GammaC_ne0

/-- info: 'TDLean.Spectral.GammaCRealAxis.arg_GammaC_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCRealAxis.arg_GammaC_real

/-- info: 'TDLean.Spectral.GammaDir.Wangl_tail2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaDir.Wangl_tail2

/-- info: 'TDLean.Spectral.GammaDir.dir_Pc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaDir.dir_Pc

/-- info: 'TDLean.Spectral.GammaDir.Wc_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaDir.Wc_ne0

/-- info: 'TDLean.Spectral.GammaDir.Pang_eq_neg_arg_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaDir.Pang_eq_neg_arg_Gamma

/-- info: 'TDLean.Spectral.GammaDir.hasSum_wang' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaDir.hasSum_wang

/-- info: 'TDLean.Spectral.SelbergDlogWeight.dlog_total_weight' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogWeight.dlog_total_weight

/-- info: 'TDLean.Spectral.SelbergDlogWeight.abel_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogWeight.abel_id

/-- info: 'TDLean.Spectral.SelbergDlogWeight.dlog_total_weight_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogWeight.dlog_total_weight_sum

/-- info: 'TDLean.Spectral.SelbergDlogWeight.dlog_ratio_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergDlogWeight.dlog_ratio_tendsto

/-- info: 'TDLean.Spectral.SelbergPin.signed_pin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPin.signed_pin

/-- info: 'TDLean.Spectral.SelbergPin.limsup_eq_neg_liminf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPin.limsup_eq_neg_liminf

/-- info: 'TDLean.Spectral.SelbergPin.signed_pin_noPNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPin.signed_pin_noPNT

/-- info: 'TDLean.Spectral.SelbergPin.pin_hyps_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPin.pin_hyps_inconsistent

/-- info: 'TDLean.Spectral.SelbergPin.not_sign_oscillation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPin.not_sign_oscillation

/-- info: 'TDLean.Spectral.SelbergSelfImprove.self_improve_of_dip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSelfImprove.self_improve_of_dip

/-- info: 'TDLean.Spectral.SelbergSelfImprove.improved_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSelfImprove.improved_bound

/-- info: 'TDLean.Spectral.SelbergSelfImprove.lambda2_dip_iff_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSelfImprove.lambda2_dip_iff_pos

/-- info: 'TDLean.Spectral.SelbergSelfImprove.lambda2_dip_hyp_iff_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSelfImprove.lambda2_dip_hyp_iff_psi

/-- info: 'TDLean.Spectral.SelbergSelfImprove.pnt_of_lambda2_dip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSelfImprove.pnt_of_lambda2_dip

/-- info: 'TDLean.Spectral.SelbergSignedConc.peak_concentration' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedConc.peak_concentration

/-- info: 'TDLean.Spectral.SelbergSignedConc.trough_concentration' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedConc.trough_concentration

/-- info: 'TDLean.Spectral.SelbergSignedConc.conc_general' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedConc.conc_general

/-- info: 'TDLean.Spectral.SelbergSignedConc.peak_hyps_eventually' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSignedConc.peak_hyps_eventually

/-- info: 'TDLean.Spectral.TintCoV.cov_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TintCoV.cov_exp

/-- info: 'TDLean.Spectral.TintCoV.nf_eq_fNewman' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TintCoV.nf_eq_fNewman

/-- info: 'TDLean.Spectral.TintCoV.nf_cauchy_tint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TintCoV.nf_cauchy_tint

/-- info: 'TDLean.Spectral.TintCoV.nf_cauchy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TintCoV.nf_cauchy

/-- info: 'TDLean.Spectral.TintCoV.pnt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TintCoV.pnt

/-- info: 'TDLean.Spectral.XiPeelComplete.xi_peel_complete' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelComplete.xi_peel_complete

/-- info: 'TDLean.Spectral.XiPeelComplete.xi_zeros_caught' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelComplete.xi_zeros_caught

/-- info: 'TDLean.Spectral.XiPeelComplete.xi_peel_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelComplete.xi_peel_entire

/-- info: 'TDLean.Spectral.XiPeelComplete.xi_peel_ge_six' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiPeelComplete.xi_peel_ge_six

/-- info: 'TDLean.Spectral.XiZeroDensity.xi_count_below' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroDensity.xi_count_below

/-- info: 'TDLean.Spectral.XiZeroDensity.xi_count_peel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroDensity.xi_count_peel

/-- info: 'TDLean.Spectral.XiZeroDensity.Bxi_growth' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroDensity.Bxi_growth

/-- info: 'TDLean.Spectral.XiZeroDensity.xi_sum_inv_sq_mult_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroDensity.xi_sum_inv_sq_mult_uncond

/-- info: 'TDLean.Spectral.XiZeroDensity.summable_xi_zeros_inv_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroDensity.summable_xi_zeros_inv_sq

/-- info: 'TDLean.Spectral.ZetaEMExtHolo.Bfn1_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExtHolo.Bfn1_holo

/-- info: 'TDLean.Spectral.ZetaEMExtHolo.HsumT_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExtHolo.HsumT_holo

/-- info: 'TDLean.Spectral.ZetaEMExtHolo.gw_holo0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExtHolo.gw_holo0

/-- info: 'TDLean.Spectral.ZetaEMExtHolo.Bfn1_eq_zetaFE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExtHolo.Bfn1_eq_zetaFE

/-- info: 'TDLean.Spectral.ZetaEMExtHolo.Bfn1_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExtHolo.Bfn1_zero

/-- info: 'TDLean.Spectral.ZetaNeg11.zeta_ext_neg11' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg11.zeta_ext_neg11

/-- info: 'TDLean.Spectral.ZetaNeg11.zetaFE_neg11' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg11.zetaFE_neg11

/-- info: 'TDLean.Spectral.ZetaNeg11.zeta_ext_neg11_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg11.zeta_ext_neg11_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg11.GamH_neg_11half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg11.GamH_neg_11half_Gamma

