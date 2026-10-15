/-
  TDLean.Audit.SpectralWave29 -- axiom guards for: Spectral theory -- wave 29 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.MellinOperatorBridge
import TDLean.Spectral.MellinTailSeries
import TDLean.Spectral.NicolasCriterion
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.RiemannHypothesisXi
import TDLean.Spectral.XiNonzero
import TDLean.Spectral.ZeroAsLimit
import TDLean.Spectral.ZetaZeroPairing

/-! ### Spectral theory -- wave 29 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.GammaExtend.GamN_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExtend.GamN_FE

/-- info: 'TDLean.Spectral.GammaExtend.GamN_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExtend.GamN_pos

/-- info: 'TDLean.Spectral.GammaExtend.GamN_coherent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExtend.GamN_coherent

/-- info: 'TDLean.Spectral.GammaExtend.GamN_eq_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExtend.GamN_eq_Gamma

/-- info: 'TDLean.Spectral.GammaExtend.prodshift_eq_ascPochhammer' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaExtend.prodshift_eq_ascPochhammer

/-- info: 'TDLean.Spectral.MellinOperatorBridge.mode_mellin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinOperatorBridge.mode_mellin

/-- info: 'TDLean.Spectral.MellinOperatorBridge.mellin_trace_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinOperatorBridge.mellin_trace_cv

/-- info: 'TDLean.Spectral.MellinOperatorBridge.trace_mellin_eq_sum_mellin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinOperatorBridge.trace_mellin_eq_sum_mellin

/-- info: 'TDLean.Spectral.MellinOperatorBridge.integral_rpow_div_exp_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinOperatorBridge.integral_rpow_div_exp_sub_one

/-- info: 'TDLean.Spectral.MellinTailSeries.tail_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailSeries.tail_series

/-- info: 'TDLean.Spectral.MellinTailSeries.bound_M' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailSeries.bound_M

/-- info: 'TDLean.Spectral.MellinTailSeries.theta_tail_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailSeries.theta_tail_factor

/-- info: 'TDLean.Spectral.MellinTailSeries.hasSum_gtl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailSeries.hasSum_gtl

/-- info: 'TDLean.Spectral.NicolasCriterion.phi_prod_primes' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NicolasCriterion.phi_prod_primes

/-- info: 'TDLean.Spectral.NicolasCriterion.reduced_residue_density' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NicolasCriterion.reduced_residue_density

/-- info: 'TDLean.Spectral.NicolasCriterion.primorial_over_phi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NicolasCriterion.primorial_over_phi

/-- info: 'TDLean.Spectral.NicolasCriterion.RH_XiC_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NicolasCriterion.RH_XiC_iff

/-- info: 'TDLean.Spectral.NicolasCriterion.Nicolas_equiv_RH_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NicolasCriterion.Nicolas_equiv_RH_iff

/-- info: 'TDLean.Spectral.PerronRemovable.phi_ext_rect_loop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronRemovable.phi_ext_rect_loop

/-- info: 'TDLean.Spectral.PerronRemovable.differentiable_phi_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronRemovable.differentiable_phi_ext

/-- info: 'TDLean.Spectral.PerronRemovable.phi_ext_eq_dslope_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronRemovable.phi_ext_eq_dslope_cpow

/-- info: 'TDLean.Spectral.PerronRemovable.qy_remainder' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronRemovable.qy_remainder

/-- info: 'TDLean.Spectral.PerronRemovable.phi_ext_rect_boundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronRemovable.phi_ext_rect_boundary

/-- info: 'TDLean.Spectral.PsiXDeriv.GPsi_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv.GPsi_deriv

/-- info: 'TDLean.Spectral.PsiXDeriv.DG_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv.DG_bound

/-- info: 'TDLean.Spectral.PsiXDeriv.DG_lipschitz' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv.DG_lipschitz

/-- info: 'TDLean.Spectral.PsiXDeriv.DG_Qe_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv.DG_Qe_bound

/-- info: 'TDLean.Spectral.PsiXDeriv.Kg1_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv.Kg1_lt

/-- info: 'TDLean.Spectral.RiemannHypothesisXi.RH_implies_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannHypothesisXi.RH_implies_strip

/-- info: 'TDLean.Spectral.RiemannHypothesisXi.XiC_zeros_in_open_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannHypothesisXi.XiC_zeros_in_open_strip

/-- info: 'TDLean.Spectral.RiemannHypothesisXi.RiemannHypothesis_iff_RH_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannHypothesisXi.RiemannHypothesis_iff_RH_zeta

/-- info: 'TDLean.Spectral.RiemannHypothesisXi.RiemannHypothesis_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannHypothesisXi.RiemannHypothesis_iff

/-- info: 'TDLean.Spectral.XiNonzero.XiC_C0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiNonzero.XiC_C0

/-- info: 'TDLean.Spectral.XiNonzero.XiC_ne0_at0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiNonzero.XiC_ne0_at0

/-- info: 'TDLean.Spectral.XiNonzero.XiC_zeros_isolated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiNonzero.XiC_zeros_isolated

/-- info: 'TDLean.Spectral.ZeroAsLimit.eta_zero_iff_collapse' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroAsLimit.eta_zero_iff_collapse

/-- info: 'TDLean.Spectral.ZeroAsLimit.eta_collapse_iff_zeta_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroAsLimit.eta_collapse_iff_zeta_zero

/-- info: 'TDLean.Spectral.ZeroAsLimit.not_collapses' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroAsLimit.not_collapses

/-- info: 'TDLean.Spectral.ZeroAsLimit.nontrivial_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroAsLimit.nontrivial_zero_iff

/-- info: 'TDLean.Spectral.ZetaZeroPairing.XiC_zero_reflect' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroPairing.XiC_zero_reflect

/-- info: 'TDLean.Spectral.ZetaZeroPairing.reflect_fixed_point' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroPairing.reflect_fixed_point

/-- info: 'TDLean.Spectral.ZetaZeroPairing.XiC_conj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroPairing.XiC_conj

/-- info: 'TDLean.Spectral.ZetaZeroPairing.XiC_zero_quadruple' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroPairing.XiC_zero_quadruple

