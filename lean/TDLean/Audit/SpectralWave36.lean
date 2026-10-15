/-
  TDLean.Audit.SpectralWave36 -- axiom guards for: Spectral theory -- wave 36 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta12Value
import TDLean.Spectral.CArgPrincipleRect
import TDLean.Spectral.CCauchyEstimate
import TDLean.Spectral.CFiniteCancel
import TDLean.Spectral.CIdentityPropDom
import TDLean.Spectral.CImpZero
import TDLean.Spectral.CPeelBound
import TDLean.Spectral.CPeelBoundGen
import TDLean.Spectral.CRealDisk
import TDLean.Spectral.CZetaMarchH
import TDLean.Spectral.FirstZeroT10
import TDLean.Spectral.HilbertPolyaCapstone
import TDLean.Spectral.JensenCountZeros
import TDLean.Spectral.PiUpperAssembly
import TDLean.Spectral.ZetaCertHalf2
import TDLean.Spectral.ZetaCertOff2
import TDLean.Spectral.ZetaNeg3

/-! ### Spectral theory -- wave 36 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta12Value.zeta_cont_12' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Value.zeta_cont_12

/-- info: 'TDLean.Spectral.BaselZeta12Value.zpart12_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Value.zpart12_cv

/-- info: 'TDLean.Spectral.BaselZeta12Value.zpart12_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Value.zpart12_bounds

/-- info: 'TDLean.Spectral.BaselZeta12Value.zetaCont_twelve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Value.zetaCont_twelve

/-- info: 'TDLean.Spectral.BaselZeta12Value.hasSum_zterm12' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Value.hasSum_zterm12

/-- info: 'TDLean.Spectral.CArgPrincipleRect.arg_principle_rect' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleRect.arg_principle_rect

/-- info: 'TDLean.Spectral.CArgPrincipleRect.arg_principle_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleRect.arg_principle_id

/-- info: 'TDLean.Spectral.CArgPrincipleRect.lsum_rect' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleRect.lsum_rect

/-- info: 'TDLean.Spectral.CArgPrincipleRect.edge_reduce' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleRect.edge_reduce

/-- info: 'TDLean.Spectral.CArgPrincipleRect.arg_principle_rect_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPrincipleRect.arg_principle_rect_logDeriv

/-- info: 'TDLean.Spectral.CCauchyEstimate.disk_value_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyEstimate.disk_value_bound

/-- info: 'TDLean.Spectral.CCauchyEstimate.disk_deriv_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyEstimate.disk_deriv_bound

/-- info: 'TDLean.Spectral.CCauchyEstimate.disk_value_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyEstimate.disk_value_bound_sharp

/-- info: 'TDLean.Spectral.CCauchyEstimate.disk_deriv_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyEstimate.disk_deriv_bound_sharp

/-- info: 'TDLean.Spectral.CFiniteCancel.prodfac_cancel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFiniteCancel.prodfac_cancel

/-- info: 'TDLean.Spectral.CFiniteCancel.ptcont_eq_off_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFiniteCancel.ptcont_eq_off_finite

/-- info: 'TDLean.Spectral.CFiniteCancel.sep_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFiniteCancel.sep_exists

/-- info: 'TDLean.Spectral.CFiniteCancel.eq_of_eqOn_compl_countable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFiniteCancel.eq_of_eqOn_compl_countable

/-- info: 'TDLean.Spectral.CIdentityPropDom.identity_propagate_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityPropDom.identity_propagate_D

/-- info: 'TDLean.Spectral.CIdentityPropDom.U_empty_or_univ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityPropDom.U_empty_or_univ

/-- info: 'TDLean.Spectral.CIdentityPropDom.chain_eqOn_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityPropDom.chain_eqOn_zero

/-- info: 'TDLean.Spectral.CIdentityPropDom.seg_all_vanish_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityPropDom.seg_all_vanish_D

/-- info: 'TDLean.Spectral.CImpZero.CImp0_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImpZero.CImp0_abs

/-- info: 'TDLean.Spectral.CImpZero.CImp0_triangle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImpZero.CImp0_triangle

/-- info: 'TDLean.Spectral.CImpZero.CImp0_coq_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImpZero.CImp0_coq_iff

/-- info: 'TDLean.Spectral.CImpZero.CImp0_of_integrableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImpZero.CImp0_of_integrableOn

/-- info: 'TDLean.Spectral.CPeelBound.peel_count_explicit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBound.peel_count_explicit

/-- info: 'TDLean.Spectral.CPeelBound.peel_length_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBound.peel_length_bound

/-- info: 'TDLean.Spectral.CPeelBound.peel_decay_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBound.peel_decay_sharp

/-- info: 'TDLean.Spectral.CPeelBoundGen.peel_count_explicit_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBoundGen.peel_count_explicit_gen

/-- info: 'TDLean.Spectral.CPeelBoundGen.peel_length_bound_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBoundGen.peel_length_bound_gen

/-- info: 'TDLean.Spectral.CPeelBoundGen.peel_decay_quarter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBoundGen.peel_decay_quarter

/-- info: 'TDLean.Spectral.CPeelBoundGen.peel_count_gen_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPeelBoundGen.peel_count_gen_sharp

/-- info: 'TDLean.Spectral.CRealDisk.real_disk_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealDisk.real_disk_zero

/-- info: 'TDLean.Spectral.CRealDisk.real_halfplane_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealDisk.real_halfplane_zero

/-- info: 'TDLean.Spectral.CZetaMarchH.march_step_h' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMarchH.march_step_h

/-- info: 'TDLean.Spectral.CZetaMarchH.march_to_h' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMarchH.march_to_h

/-- info: 'TDLean.Spectral.CZetaMarchH.region_reach' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMarchH.region_reach

/-- info: 'TDLean.Spectral.CZetaMarchH.region_reach_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMarchH.region_reach_open

/-- info: 'TDLean.Spectral.FirstZeroT10.msum10_b' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT10.msum10_b

/-- info: 'TDLean.Spectral.FirstZeroT10.xir_10_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT10.xir_10_pos

/-- info: 'TDLean.Spectral.FirstZeroT10.xi_ne_zero_10' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT10.xi_ne_zero_10

/-- info: 'TDLean.Spectral.JensenCountZeros.jensen_count_zeros' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountZeros.jensen_count_zeros

/-- info: 'TDLean.Spectral.JensenCountZeros.jensen_count_zeros_circleAverage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountZeros.jensen_count_zeros_circleAverage

/-- info: 'TDLean.Spectral.JensenCountZeros.jensen_count_zeros_half' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountZeros.jensen_count_zeros_half

/-- info: 'TDLean.Spectral.PiUpperAssembly.pi_le_Dseq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperAssembly.pi_le_Dseq

/-- info: 'TDLean.Spectral.PiUpperAssembly.pi_upper_of_theta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperAssembly.pi_upper_of_theta

/-- info: 'TDLean.Spectral.PiUpperAssembly.theta_ratio_cv1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperAssembly.theta_ratio_cv1

/-- info: 'TDLean.Spectral.PiUpperAssembly.pi_upper_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperAssembly.pi_upper_uncond

/-- info: 'TDLean.Spectral.PiUpperAssembly.pi_upper_uncond_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperAssembly.pi_upper_uncond_PNT

/-- info: 'TDLean.Spectral.HilbertPolyaCapstone.berry_keating_summary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HilbertPolyaCapstone.berry_keating_summary

/-- info: 'TDLean.Spectral.HilbertPolyaCapstone.hilbert_polya_open_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HilbertPolyaCapstone.hilbert_polya_open_holds

/-- info: 'TDLean.Spectral.HilbertPolyaCapstone.rh_conditional_realization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HilbertPolyaCapstone.rh_conditional_realization

/-- info: 'TDLean.Spectral.HilbertPolyaCapstone.halfwinding_15_22' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HilbertPolyaCapstone.halfwinding_15_22

/-- info: 'TDLean.Spectral.ZetaNeg3.zeta_ext_neg3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg3.zeta_ext_neg3

/-- info: 'TDLean.Spectral.ZetaNeg3.zetaFE_neg3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg3.zetaFE_neg3

/-- info: 'TDLean.Spectral.ZetaNeg3.zeta_ext_neg3_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg3.zeta_ext_neg3_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg3.GamH_neg_3half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg3.GamH_neg_3half_Gamma

/-- info: 'TDLean.Spectral.ZetaCertHalf2.zeta_half_2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertHalf2.zeta_half_2

/-- info: 'TDLean.Spectral.ZetaCertHalf2.IzetaS_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertHalf2.IzetaS_half

/-- info: 'TDLean.Spectral.ZetaCertHalf2.zetaCont_half_2_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertHalf2.zetaCont_half_2_bounds

/-- info: 'TDLean.Spectral.ZetaCertHalf2.zetaCont_half_2_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertHalf2.zetaCont_half_2_ne_zero

/-- info: 'TDLean.Spectral.ZetaCertOff2.zeta_off_line_3half_2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertOff2.zeta_off_line_3half_2

/-- info: 'TDLean.Spectral.ZetaCertOff2.zetaCont_3half_2_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertOff2.zetaCont_3half_2_bounds

/-- info: 'TDLean.Spectral.ZetaCertOff2.zetaCont_3half_2_im_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCertOff2.zetaCont_3half_2_im_neg

