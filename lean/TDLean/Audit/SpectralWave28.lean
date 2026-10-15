/-
  TDLean.Audit.SpectralWave28 -- axiom guards for: Spectral theory -- wave 28 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinRecInert
import TDLean.Spectral.GammaOne
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.GammaTailC
import TDLean.Spectral.MellinCoV
import TDLean.Spectral.MellinKernel
import TDLean.Spectral.PerronPower
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ThetaDeriv2

/-! ### Spectral theory -- wave 28 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinRecInert.cubic_reciprocity_inert' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRecInert.cubic_reciprocity_inert

/-- info: 'TDLean.Spectral.CEisensteinRecInert.relation_A_inert' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRecInert.relation_A_inert

/-- info: 'TDLean.Spectral.CEisensteinRecInert.frob_twice' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRecInert.frob_twice

/-- info: 'TDLean.Spectral.CEisensteinRecInert.cubic_reciprocity_inert_chnMC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRecInert.cubic_reciprocity_inert_chnMC

/-- info: 'TDLean.Spectral.CEisensteinRecInert.reciprocity_example_2' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRecInert.reciprocity_example_2

/-- info: 'TDLean.Spectral.GammaOne.Gam_1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaOne.Gam_1

/-- info: 'TDLean.Spectral.GammaOne.gnear_1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaOne.gnear_1

/-- info: 'TDLean.Spectral.GammaOne.gtail_1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaOne.gtail_1

/-- info: 'TDLean.Spectral.GammaOne.Gamma_one'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaOne.Gamma_one'

/-- info: 'TDLean.Spectral.GammaRecur.Gam_recur' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaRecur.Gam_recur

/-- info: 'TDLean.Spectral.GammaRecur.ibp_finite' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaRecur.ibp_finite

/-- info: 'TDLean.Spectral.GammaRecur.Gs_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaRecur.Gs_deriv

/-- info: 'TDLean.Spectral.GammaRecur.Gam_nat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaRecur.Gam_nat

/-- info: 'TDLean.Spectral.GammaTailC.gtailC_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaTailC.gtailC_entire

/-- info: 'TDLean.Spectral.GammaTailC.gtailC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaTailC.gtailC_agree

/-- info: 'TDLean.Spectral.GammaTailC.differentiable_gtailC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaTailC.differentiable_gtailC

/-- info: 'TDLean.Spectral.GammaTailC.gnearC_add_gtailC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaTailC.gnearC_add_gtailC

/-- info: 'TDLean.Spectral.GammaTailC.Cmod_remGtC_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaTailC.Cmod_remGtC_le

/-- info: 'TDLean.Spectral.MellinCoV.cov_recip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinCoV.cov_recip

/-- info: 'TDLean.Spectral.MellinCoV.rk_pint_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinCoV.rk_pint_eq

/-- info: 'TDLean.Spectral.MellinCoV.recip_eq_gnear' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinCoV.recip_eq_gnear

/-- info: 'TDLean.Spectral.MellinCoV.recip_eq_gnear_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinCoV.recip_eq_gnear_Ioi

/-- info: 'TDLean.Spectral.MellinKernel.mellin_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinKernel.mellin_scale

/-- info: 'TDLean.Spectral.MellinKernel.mellin_scale_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinKernel.mellin_scale_Gamma

/-- info: 'TDLean.Spectral.MellinKernel.gnk_scale_pt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinKernel.gnk_scale_pt

/-- info: 'TDLean.Spectral.PerronPower.perron_residue_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPower.perron_residue_circle

/-- info: 'TDLean.Spectral.PerronPower.perron_residue_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPower.perron_residue_circleIntegral

/-- info: 'TDLean.Spectral.PerronPower.perron_residue_circle_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPower.perron_residue_circle_all

/-- info: 'TDLean.Spectral.PerronPower.Kperron_eq_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronPower.Kperron_eq_cpow

/-- info: 'TDLean.Spectral.RiemannThetaFE.J_symmetric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannThetaFE.J_symmetric

/-- info: 'TDLean.Spectral.RiemannThetaFE.xi_eq_J' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannThetaFE.xi_eq_J

/-- info: 'TDLean.Spectral.RiemannThetaFE.J_eq_completedZeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannThetaFE.J_eq_completedZeta

/-- info: 'TDLean.Spectral.RiemannThetaFE.J_eq_zeta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannThetaFE.J_eq_zeta

/-- info: 'TDLean.Spectral.RiemannThetaFE.J_symmetric_completedZeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannThetaFE.J_symmetric_completedZeta

/-- info: 'TDLean.Spectral.RiemannXiEntire.XiC_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannXiEntire.XiC_entire

/-- info: 'TDLean.Spectral.RiemannXiEntire.XiC_symmetric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannXiEntire.XiC_symmetric

/-- info: 'TDLean.Spectral.RiemannXiEntire.XiC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannXiEntire.XiC_agree

/-- info: 'TDLean.Spectral.RiemannXiEntire.XiC_eq_xi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannXiEntire.XiC_eq_xi

/-- info: 'TDLean.Spectral.RiemannXiEntire.XiC_zeros_in_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannXiEntire.XiC_zeros_in_strip

/-- info: 'TDLean.Spectral.ThetaDeriv2.DPsi_lipschitz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv2.DPsi_lipschitz

/-- info: 'TDLean.Spectral.ThetaDeriv2.dtheta_partial_lip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv2.dtheta_partial_lip

/-- info: 'TDLean.Spectral.ThetaDeriv2.DPsi_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv2.DPsi_lipschitzOnWith

/-- info: 'TDLean.Spectral.ThetaDeriv2.hasDerivAt_deriv_Psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDeriv2.hasDerivAt_deriv_Psi

