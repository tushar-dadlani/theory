/-
  TDLean.Audit.SpectralNewmanWave1 -- axiom guards for: Newman contour bricks E5-E7
  (`spectral-theory/Newman{Contour,Cutoff,KernelCut,Deform,ML,E6,E7}`), LEDGER §3.14c.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PNT.NewmanBricks

/-! ### Newman contour bricks E5-E7

Whitespace-lax so the guards do not depend on line wrapping. Every headline is tier L1. -/

/-- info: 'TDLean.PNT.NewmanBricks.ptcontC_iff_continuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.ptcontC_iff_continuous

/-- info: 'TDLean.PNT.NewmanBricks.continuous_sub_mul_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.continuous_sub_mul_add

/-- info: 'TDLean.PNT.NewmanBricks.continuous_of_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.continuous_of_entire

/-- info: 'TDLean.PNT.NewmanBricks.continuousAt_inv_of_ne' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.continuousAt_inv_of_ne

/-- info: 'TDLean.PNT.NewmanBricks.abs_re_im_le_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.abs_re_im_le_norm

/-- info: 'TDLean.PNT.NewmanBricks.continuous_mul_cutoff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.continuous_mul_cutoff

/-- info: 'TDLean.PNT.NewmanBricks.continuous_mul_cutoff_nonvacuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.continuous_mul_cutoff_nonvacuous

/-- info: 'TDLean.PNT.NewmanBricks.differentiableAt_newmanKernel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.differentiableAt_newmanKernel

/-- info: 'TDLean.PNT.NewmanBricks.norm_newmanKernel_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_newmanKernel_le

/-- info: 'TDLean.PNT.NewmanBricks.norm_newman_integrand_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_newman_integrand_le

/-- info: 'TDLean.PNT.NewmanBricks.norm_newman_integrand_nearaxis' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_newman_integrand_nearaxis

/-- info: 'TDLean.PNT.NewmanBricks.norm_gT_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_gT_left

/-- info: 'TDLean.PNT.NewmanBricks.norm_sub_gT_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_sub_gT_right

/-- info: 'TDLean.PNT.NewmanBricks.chord_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.chord_ML

/-- info: 'TDLean.PNT.NewmanBricks.expT_entire_at0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.expT_entire_at0

/-- info: 'TDLean.PNT.NewmanBricks.gT_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.gT_entire

/-- info: 'TDLean.PNT.NewmanBricks.contour_geometry' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.contour_geometry

/-- info: 'TDLean.PNT.NewmanBricks.newman_contour_gT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.newman_contour_gT

/-- info: 'TDLean.PNT.NewmanBricks.alpha_of_delta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.alpha_of_delta

/-- info: 'TDLean.PNT.NewmanBricks.newman_region_params' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.newman_region_params

/-- info: 'TDLean.PNT.NewmanBricks.cos_sin_two_pi_sub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.cos_sin_two_pi_sub

/-- info: 'TDLean.PNT.NewmanBricks.cos_le_far' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.cos_le_far

/-- info: 'TDLean.PNT.NewmanBricks.arc_far_end' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.arc_far_end

/-- info: 'TDLean.PNT.NewmanBricks.chord_eq_farArc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.chord_eq_farArc

/-- info: 'TDLean.PNT.NewmanBricks.norm_arcPiece_g_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_arcPiece_g_le

/-- info: 'TDLean.PNT.NewmanBricks.norm_chord_g_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.norm_chord_g_le

/-- info: 'TDLean.PNT.NewmanBricks.newman_bound_explicit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.newman_bound_explicit

/-- info: 'TDLean.PNT.NewmanBricks.newman_bound_explicit_nonvacuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.newman_bound_explicit_nonvacuous

/-- info: 'TDLean.PNT.NewmanBricks.exp_decay_below' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.exp_decay_below

/-- info: 'TDLean.PNT.NewmanBricks.gT_at_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.gT_at_zero

/-- info: 'TDLean.PNT.NewmanBricks.gT_zero_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.gT_zero_tendsto

/-- info: 'TDLean.PNT.NewmanBricks.fNewman_integral_cauchy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.fNewman_integral_cauchy

/-- info: 'TDLean.PNT.NewmanBricks.pnt_nat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PNT.NewmanBricks.pnt_nat
