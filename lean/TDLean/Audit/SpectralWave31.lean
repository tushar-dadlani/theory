/-
  TDLean.Audit.SpectralWave31 -- axiom guards for: Spectral theory -- wave 31 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CCauchyFull
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.CSquareNoZero
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.CriticalLine
import TDLean.Spectral.ExplicitFormulaMainTerm
import TDLean.Spectral.ExplicitFormulaPoleZero
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.NewmanNearAxis
import TDLean.Spectral.PerronEdge
import TDLean.Spectral.PerronVertical
import TDLean.Spectral.PsiXDeriv3
import TDLean.Spectral.WeilPositivityReduction
import TDLean.Spectral.ZetaCompleted
import TDLean.Spectral.ZetaCriticalLine

/-! ### Spectral theory -- wave 31 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CCauchyFull.cauchy_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFull.cauchy_interior

/-- info: 'TDLean.Spectral.CCauchyFull.cauchy_interior_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFull.cauchy_interior_differentiable

/-- info: 'TDLean.Spectral.CCauchyFull.cauchy_interior_circleIntegral'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFull.cauchy_interior_circleIntegral'

/-- info: 'TDLean.Spectral.CRemovableExtDom.cauchy_interior_dom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExtDom.cauchy_interior_dom

/-- info: 'TDLean.Spectral.CRemovableExtDom.rphi_ptcont_dom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExtDom.rphi_ptcont_dom

/-- info: 'TDLean.Spectral.CRemovableExtDom.continuousAt_rphi_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExtDom.continuousAt_rphi_iff

/-- info: 'TDLean.Spectral.CRemovableExtDom.cauchy_interior_dom_diffContOnCl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRemovableExtDom.cauchy_interior_dom_diffContOnCl

/-- info: 'TDLean.Spectral.CSquareNoZero.square_no_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSquareNoZero.square_no_zero

/-- info: 'TDLean.Spectral.CSquareNoZero.box_mvt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSquareNoZero.box_mvt

/-- info: 'TDLean.Spectral.CSquareNoZero.vert_mvt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSquareNoZero.vert_mvt

/-- info: 'TDLean.Spectral.CSquareNoZero.box_mvt_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSquareNoZero.box_mvt_sharp

/-- info: 'TDLean.Spectral.CSquareNoZero.square_no_zero_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSquareNoZero.square_no_zero_sharp

/-- info: 'TDLean.Spectral.CoherenceSingularity.coherence_line' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoherenceSingularity.coherence_line

/-- info: 'TDLean.Spectral.CoherenceSingularity.XiC_line_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoherenceSingularity.XiC_line_conj

/-- info: 'TDLean.Spectral.CoherenceSingularity.RH_is_coherence' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoherenceSingularity.RH_is_coherence

/-- info: 'TDLean.Spectral.CoherenceSingularity.xir_eq_xi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoherenceSingularity.xir_eq_xi

/-- info: 'TDLean.Spectral.CoherenceSingularity.xir_zero_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoherenceSingularity.xir_zero_pos

/-- info: 'TDLean.Spectral.CriticalLine.eta_at_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalLine.eta_at_half

/-- info: 'TDLean.Spectral.CriticalLine.eta_at_half_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalLine.eta_at_half_zetaCont

/-- info: 'TDLean.Spectral.CriticalLine.zetaCont_half_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalLine.zetaCont_half_ne_zero

/-- info: 'TDLean.Spectral.CriticalLine.zetaCont_ne_zero_of_mem_criticalLine_real' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalLine.zetaCont_ne_zero_of_mem_criticalLine_real

/-- info: 'TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1

/-- info: 'TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_all

/-- info: 'TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_eq_circleIntegral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_eq_circleIntegral

/-- info: 'TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaMainTerm.rect_residue_pole1_cpow

/-- info: 'TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC

/-- info: 'TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_all

/-- info: 'TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_eq_circleIntegral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_eq_circleIntegral

/-- info: 'TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_poleC_cpow

/-- info: 'TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_pole1_of_poleC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaPoleZero.rect_residue_pole1_of_poleC

/-- info: 'TDLean.Spectral.IntervalGint.Igint_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalGint.Igint_sound

/-- info: 'TDLean.Spectral.IntervalGint.IPsi_x_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalGint.IPsi_x_sound

/-- info: 'TDLean.Spectral.IntervalGint.Igint_eval' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalGint.Igint_eval

/-- info: 'TDLean.Spectral.IntervalGint.gint_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalGint.gint_enclosure

/-- info: 'TDLean.Spectral.NewmanNearAxis.gleft_nearaxis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanNearAxis.gleft_nearaxis

/-- info: 'TDLean.Spectral.NewmanNearAxis.gleft_nearaxis_arc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanNearAxis.gleft_nearaxis_arc

/-- info: 'TDLean.Spectral.NewmanNearAxis.gleft_nearaxis_arcIntegralOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanNearAxis.gleft_nearaxis_arcIntegralOn

/-- info: 'TDLean.Spectral.NewmanNearAxis.tendsto_gleft_nearaxis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanNearAxis.tendsto_gleft_nearaxis

/-- info: 'TDLean.Spectral.PerronEdge.horiz_edge_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronEdge.horiz_edge_bound

/-- info: 'TDLean.Spectral.PerronEdge.horiz_edge_bound_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronEdge.horiz_edge_bound_sharp

/-- info: 'TDLean.Spectral.PerronEdge.horiz_edge_bound_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronEdge.horiz_edge_bound_cpow

/-- info: 'TDLean.Spectral.PerronEdge.int_kRpower_Ld' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronEdge.int_kRpower_Ld

/-- info: 'TDLean.Spectral.PerronEdge.int_kRpower_Ld_rpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronEdge.int_kRpower_Ld_rpow

/-- info: 'TDLean.Spectral.PerronVertical.right_edge_Vraw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronVertical.right_edge_Vraw

/-- info: 'TDLean.Spectral.PerronVertical.right_edge_Vraw_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronVertical.right_edge_Vraw_all

/-- info: 'TDLean.Spectral.PerronVertical.right_edge_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronVertical.right_edge_eq_integral

/-- info: 'TDLean.Spectral.PerronVertical.Vraw_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronVertical.Vraw_eq_integral

/-- info: 'TDLean.Spectral.PerronVertical.right_edge_div_two_pi_I' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronVertical.right_edge_div_two_pi_I

/-- info: 'TDLean.Spectral.PsiXDeriv3.Sig_Qe_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv3.Sig_Qe_bound

/-- info: 'TDLean.Spectral.PsiXDeriv3.D4G_Qe_bdd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv3.D4G_Qe_bdd

/-- info: 'TDLean.Spectral.PsiXDeriv3.iteratedDeriv_GPsi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv3.iteratedDeriv_GPsi

/-- info: 'TDLean.Spectral.PsiXDeriv3.iteratedDeriv_GPsi_Qe_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv3.iteratedDeriv_GPsi_Qe_bound

/-- info: 'TDLean.Spectral.PsiXDeriv3.D3G_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiXDeriv3.D3G_lipschitzOnWith

/-- info: 'TDLean.Spectral.WeilPositivityReduction.weil_positivity_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeilPositivityReduction.weil_positivity_reduction

/-- info: 'TDLean.Spectral.WeilPositivityReduction.RH_iff_WeilPositive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeilPositivityReduction.RH_iff_WeilPositive

/-- info: 'TDLean.Spectral.WeilPositivityReduction.W_hyps_iff_conclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeilPositivityReduction.W_hyps_iff_conclusion

/-- info: 'TDLean.Spectral.WeilPositivityReduction.line_defect_eq_dist_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeilPositivityReduction.line_defect_eq_dist_sq

/-- info: 'TDLean.Spectral.ZetaCompleted.zeta_completed_eq_J' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCompleted.zeta_completed_eq_J

/-- info: 'TDLean.Spectral.ZetaCompleted.zeta_completed_eq_completedZeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCompleted.zeta_completed_eq_completedZeta

/-- info: 'TDLean.Spectral.ZetaCompleted.zeta_completed_eq_Gamma_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCompleted.zeta_completed_eq_Gamma_zetaSeries

/-- info: 'TDLean.Spectral.ZetaCompleted.per_n_val' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCompleted.per_n_val

/-- info: 'TDLean.Spectral.ZetaCriticalLine.XiC_real_on_line' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCriticalLine.XiC_real_on_line

/-- info: 'TDLean.Spectral.ZetaCriticalLine.XiC_on_line_eq_Zline' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCriticalLine.XiC_on_line_eq_Zline

/-- info: 'TDLean.Spectral.ZetaCriticalLine.XiC_half_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaCriticalLine.XiC_half_pos

