/-
  TDLean.Audit.SpectralWave27 -- axiom guards for: Spectral theory -- wave 27 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinReciprocity
import TDLean.Spectral.CharSelectorSeries
import TDLean.Spectral.GammaReal
import TDLean.Spectral.KappaOmega
import TDLean.Spectral.MassGap
import TDLean.Spectral.MellinHead
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.TGrowthBound
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.XMomentMajorant

/-! ### Spectral theory -- wave 27 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinReciprocity.cubic_reciprocity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinReciprocity.cubic_reciprocity

/-- info: 'TDLean.Spectral.CEisensteinReciprocity.mu3_solve' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinReciprocity.mu3_solve

/-- info: 'TDLean.Spectral.CEisensteinReciprocity.Jsum_primary_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinReciprocity.Jsum_primary_eq

/-- info: 'TDLean.Spectral.CEisensteinReciprocity.not_reciprocity_without_primary' does not depend
on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinReciprocity.not_reciprocity_without_primary

/-- info: 'TDLean.Spectral.CharSelectorSeries.selector_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharSelectorSeries.selector_identity

/-- info: 'TDLean.Spectral.CharSelectorSeries.selector_pointwise' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharSelectorSeries.selector_pointwise

/-- info: 'TDLean.Spectral.CharSelectorSeries.Ares_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharSelectorSeries.Ares_hasSum

/-- info: 'TDLean.Spectral.CharSelectorSeries.select_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharSelectorSeries.select_neg_logDeriv

/-- info: 'TDLean.Spectral.GammaReal.Gam_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaReal.Gam_nonneg

/-- info: 'TDLean.Spectral.GammaReal.Gam_eq_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaReal.Gam_eq_Gamma

/-- info: 'TDLean.Spectral.GammaReal.mellin_eq_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaReal.mellin_eq_Gamma

/-- info: 'TDLean.Spectral.GammaReal.Gam_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaReal.Gam_pos

/-- info: 'TDLean.Spectral.KappaOmega.kappa_omega_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaOmega.kappa_omega_pos

/-- info: 'TDLean.Spectral.KappaOmega.not_kappa_omega_lower_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaOmega.not_kappa_omega_lower_bound

/-- info: 'TDLean.Spectral.KappaOmega.kappa_omega_lower_bound_fails_over' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaOmega.kappa_omega_lower_bound_fails_over

/-- info: 'TDLean.Spectral.KappaOmega.range_kappa_omega' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaOmega.range_kappa_omega

/-- info: 'TDLean.Spectral.MassGap.gap_is_mass_gap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGap.gap_is_mass_gap

/-- info: 'TDLean.Spectral.MassGap.mu_energy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGap.mu_energy

/-- info: 'TDLean.Spectral.MassGap.excite_perm_weights' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGap.excite_perm_weights

/-- info: 'TDLean.Spectral.MassGap.has_mass_gap_excite_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGap.has_mass_gap_excite_iff

/-- info: 'TDLean.Spectral.MassGap.laplacian_hasEigenvector' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGap.laplacian_hasEigenvector

/-- info: 'TDLean.Spectral.MellinHead.Hu_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHead.Hu_spec

/-- info: 'TDLean.Spectral.MellinHead.hker_eq_expand' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHead.hker_eq_expand

/-- info: 'TDLean.Spectral.MellinHead.Hu_eq_head' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHead.Hu_eq_head

/-- info: 'TDLean.Spectral.MellinHead.T_add_Hu' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHead.T_add_Hu

/-- info: 'TDLean.Spectral.MellinHead.T_add_Hu_eq_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHead.T_add_Hu_eq_zeta

/-- info: 'TDLean.Spectral.PsiXSpace.exp_neg_pi_small' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXSpace.exp_neg_pi_small

/-- info: 'TDLean.Spectral.PsiXSpace.Psi_simple' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXSpace.Psi_simple

/-- info: 'TDLean.Spectral.PsiXSpace.Psi_xspace' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXSpace.Psi_xspace

/-- info: 'TDLean.Spectral.PsiXSpace.Psi_xspace_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXSpace.Psi_xspace_abs

/-- info: 'TDLean.Spectral.TGrowthBound.T_growth' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TGrowthBound.T_growth

/-- info: 'TDLean.Spectral.TGrowthBound.T_growth_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TGrowthBound.T_growth_pos

/-- info: 'TDLean.Spectral.TGrowthBound.pow_exp_max' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TGrowthBound.pow_exp_max

/-- info: 'TDLean.Spectral.TGrowthBound.edkr_improper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TGrowthBound.edkr_improper

/-- info: 'TDLean.Spectral.TGrowthBound.T_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TGrowthBound.T_mono

/-- info: 'TDLean.Spectral.ThetaDeriv.Psi_derivable' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv.Psi_derivable

/-- info: 'TDLean.Spectral.ThetaDeriv.Psi_derivable_of_gt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv.Psi_derivable_of_gt

/-- info: 'TDLean.Spectral.ThetaDeriv.dtheta_CVU' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv.dtheta_CVU

/-- info: 'TDLean.Spectral.ThetaDeriv.DPsi_abs_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv.DPsi_abs_bound

/-- info: 'TDLean.Spectral.ThetaDeriv.deriv_Psi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv.deriv_Psi

/-- info: 'TDLean.Spectral.ThetaTailEntire.TC_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailEntire.TC_entire

/-- info: 'TDLean.Spectral.ThetaTailEntire.TC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailEntire.TC_agree

/-- info: 'TDLean.Spectral.ThetaTailEntire.TC_eq_mellinTail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailEntire.TC_eq_mellinTail

/-- info: 'TDLean.Spectral.ThetaTailEntire.differentiable_TC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailEntire.differentiable_TC

/-- info: 'TDLean.Spectral.ThetaTailEntire.Cmod_remC_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailEntire.Cmod_remC_le

/-- info: 'TDLean.Spectral.XMomentMajorant.mterm_geo_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentMajorant.mterm_geo_bound

/-- info: 'TDLean.Spectral.XMomentMajorant.mterm_joint_at0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentMajorant.mterm_joint_at0

/-- info: 'TDLean.Spectral.XMomentMajorant.wpow_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentMajorant.wpow_half

/-- info: 'TDLean.Spectral.XMomentMajorant.summable_mterm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentMajorant.summable_mterm

