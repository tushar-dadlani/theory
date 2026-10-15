/-
  TDLean.Audit.SpectralWave30 -- axiom guards for: Spectral theory -- wave 30 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CAnalyticTower
import TDLean.Spectral.CClampedTower
import TDLean.Spectral.CRemovableExt
import TDLean.Spectral.EtaZetaStrip
import TDLean.Spectral.GammaCLogTerm
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.MellinHeadSeries
import TDLean.Spectral.MertensThird
import TDLean.Spectral.NewmanGLeft
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.SpectralReflectionBridge
import TDLean.Spectral.XMomentSum
import TDLean.Spectral.ZetaZeroQuadruple

/-! ### Spectral theory -- wave 30 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CAnalyticTower.Psi_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTower.Psi_step

/-- info: 'TDLean.Spectral.CAnalyticTower.fseq_chain' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTower.fseq_chain

/-- info: 'TDLean.Spectral.CAnalyticTower.iteratedDeriv_eq_cauchyTower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTower.iteratedDeriv_eq_cauchyTower

/-- info: 'TDLean.Spectral.CAnalyticTower.fseq_eq_iteratedDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAnalyticTower.fseq_eq_iteratedDeriv

/-- info: 'TDLean.Spectral.CClampedTower.Gclamp_cc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampedTower.Gclamp_cc

/-- info: 'TDLean.Spectral.CClampedTower.Gclamp_hol' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampedTower.Gclamp_hol

/-- info: 'TDLean.Spectral.CClampedTower.Gclamp_ptc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampedTower.Gclamp_ptc

/-- info: 'TDLean.Spectral.CClampedTower.Gclamp_analyticOnNhd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampedTower.Gclamp_analyticOnNhd

/-- info: 'TDLean.Spectral.CRemovableExt.rphi_cc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExt.rphi_cc

/-- info: 'TDLean.Spectral.CRemovableExt.rphi_holo_off' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExt.rphi_holo_off

/-- info: 'TDLean.Spectral.CRemovableExt.rphi_eq_dslope' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExt.rphi_eq_dslope

/-- info: 'TDLean.Spectral.CRemovableExt.rphi_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExt.rphi_differentiable

/-- info: 'TDLean.Spectral.EtaZetaStrip.eta_zeta_cont_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStrip.eta_zeta_cont_strip

/-- info: 'TDLean.Spectral.EtaZetaStrip.eta_collapse_iff_zeta_zero_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStrip.eta_collapse_iff_zeta_zero_strip

/-- info: 'TDLean.Spectral.EtaZetaStrip.not_collapses_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStrip.not_collapses_strip

/-- info: 'TDLean.Spectral.EtaZetaStrip.zetaCont_ofReal_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStrip.zetaCont_ofReal_ne_zero

/-- info: 'TDLean.Spectral.GammaCLogTerm.tterm_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogTerm.tterm_deriv

/-- info: 'TDLean.Spectral.GammaCLogTerm.tterm_0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogTerm.tterm_0

/-- info: 'TDLean.Spectral.GammaCLogTerm.Cmod_dgterm_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogTerm.Cmod_dgterm_le

/-- info: 'TDLean.Spectral.GammaCLogTerm.tterm_eq_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCLogTerm.tterm_eq_log

/-- info: 'TDLean.Spectral.IntegrandLip.dgint_lip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip.dgint_lip

/-- info: 'TDLean.Spectral.IntegrandLip.gint_midpoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip.gint_midpoint

/-- info: 'TDLean.Spectral.IntegrandLip.gint_midpoint_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip.gint_midpoint_integral

/-- info: 'TDLean.Spectral.IntegrandLip.Mfin_16_log5_lt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntegrandLip.Mfin_16_log5_lt

/-- info: 'TDLean.Spectral.ZetaZeroQuadruple.TC_conj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroQuadruple.TC_conj

/-- info: 'TDLean.Spectral.ZetaZeroQuadruple.XiC_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroQuadruple.XiC_conj

/-- info: 'TDLean.Spectral.ZetaZeroQuadruple.XiC_zero_quadruple' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroQuadruple.XiC_zero_quadruple

/-- info: 'TDLean.Spectral.ZetaZeroQuadruple.line_reflection_fixed_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroQuadruple.line_reflection_fixed_iff

/-- info: 'TDLean.Spectral.ZetaZeroQuadruple.RiemannHypothesis_iff_zeros_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroQuadruple.RiemannHypothesis_iff_zeros_fixed

/-- info: 'TDLean.Spectral.MellinHeadSeries.head_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHeadSeries.head_series

/-- info: 'TDLean.Spectral.MellinHeadSeries.hasSum_gnl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHeadSeries.hasSum_gnl

/-- info: 'TDLean.Spectral.MellinHeadSeries.hasSum_T_add_Hu' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHeadSeries.hasSum_T_add_Hu

/-- info: 'TDLean.Spectral.MellinHeadSeries.head_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHeadSeries.head_finite

/-- info: 'TDLean.Spectral.MellinHeadSeries.gnl_add_gtl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinHeadSeries.gnl_add_gtl

/-- info: 'TDLean.Spectral.MertensThird.MertProd_is_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThird.MertProd_is_product

/-- info: 'TDLean.Spectral.MertensThird.MertProd_eq_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThird.MertProd_eq_prod

/-- info: 'TDLean.Spectral.MertensThird.MertProd_log_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThird.MertProd_log_converges

/-- info: 'TDLean.Spectral.MertensThird.MertensThird_iff_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThird.MertensThird_iff_product

/-- info: 'TDLean.Spectral.MertensThird.MertensThird_iff_deep_input' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThird.MertensThird_iff_deep_input

/-- info: 'TDLean.Spectral.NewmanGLeft.gleft_decay' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGLeft.gleft_decay

/-- info: 'TDLean.Spectral.NewmanGLeft.gleft_arc_decay' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGLeft.gleft_arc_decay

/-- info: 'TDLean.Spectral.NewmanGLeft.gleft_arc_decay_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGLeft.gleft_arc_decay_sharp

/-- info: 'TDLean.Spectral.NewmanGLeft.tendsto_gleft_arc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGLeft.tendsto_gleft_arc

/-- info: 'TDLean.Spectral.PerronKernel.perron_rect_residue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronKernel.perron_rect_residue

/-- info: 'TDLean.Spectral.PerronKernel.perron_rect_residue_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronKernel.perron_rect_residue_all

/-- info: 'TDLean.Spectral.PerronKernel.perron_rect_boundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronKernel.perron_rect_boundary

/-- info: 'TDLean.Spectral.PerronKernel.perron_rect_eq_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronKernel.perron_rect_eq_circleIntegral

/-- info: 'TDLean.Spectral.PerronKernel.edge_split_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronKernel.edge_split_all

/-- info: 'TDLean.Spectral.SpectralReflectionBridge.RH_iff_no_left' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralReflectionBridge.RH_iff_no_left

/-- info: 'TDLean.Spectral.SpectralReflectionBridge.RH_iff_no_right' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralReflectionBridge.RH_iff_no_right

/-- info: 'TDLean.Spectral.SpectralReflectionBridge.RH_iff_zetaCont_no_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralReflectionBridge.RH_iff_zetaCont_no_left

/-- info: 'TDLean.Spectral.SpectralReflectionBridge.Srefl_eq_pointReflection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralReflectionBridge.Srefl_eq_pointReflection

/-- info: 'TDLean.Spectral.SpectralReflectionBridge.Sbar_fixed_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralReflectionBridge.Sbar_fixed_iff

/-- info: 'TDLean.Spectral.XMomentSum.Sig_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentSum.Sig_deriv

/-- info: 'TDLean.Spectral.XMomentSum.Sig_deriv_of_gt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentSum.Sig_deriv_of_gt

/-- info: 'TDLean.Spectral.XMomentSum.Sig0_eq_GPsi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentSum.Sig0_eq_GPsi

/-- info: 'TDLean.Spectral.XMomentSum.Sig1_eq_neg_DG' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentSum.Sig1_eq_neg_DG

/-- info: 'TDLean.Spectral.XMomentSum.hasDerivAt_deriv2_GPsi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XMomentSum.hasDerivAt_deriv2_GPsi

