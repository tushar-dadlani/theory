/-
  TDLean.Audit.SpectralWave20 -- axiom guards for: Spectral theory -- wave 20 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinCyc
import TDLean.Spectral.CEisensteinJPrimary
import TDLean.Spectral.CEisensteinSupp2
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.CharTailBound
import TDLean.Spectral.ErdosSelberg
import TDLean.Spectral.FourierConverge
import TDLean.Spectral.HyperbolaLower
import TDLean.Spectral.MertensThirdThm
import TDLean.Spectral.NewmanPhiTerm
import TDLean.Spectral.SelbergAverageSigned

/-! ### Spectral theory -- wave 20 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinCyc.toAMA_cmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCyc.toAMA_cmul

/-- info: 'TDLean.Spectral.CEisensteinCyc.beq_iff_toAMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCyc.beq_iff_toAMA

/-- info: 'TDLean.Spectral.CEisensteinCyc.toAMA_surjective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCyc.toAMA_surjective

/-- info: 'TDLean.Spectral.CEisensteinCyc.cmul_assoc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCyc.cmul_assoc

/-- info: 'TDLean.Spectral.CEisensteinCyc.cpow_czeta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCyc.cpow_czeta

/-- info: 'TDLean.Spectral.CEisensteinJPrimary.Jsum_primary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJPrimary.Jsum_primary

/-- info: 'TDLean.Spectral.CEisensteinJPrimary.Jsum_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJPrimary.Jsum_assoc

/-- info: 'TDLean.Spectral.CEisensteinJPrimary.roots_exist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJPrimary.roots_exist

/-- info: 'TDLean.Spectral.CEisensteinJPrimary.jacobiSum_primary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJPrimary.jacobiSum_primary

/-- info: 'TDLean.Spectral.CEisensteinJPrimary.jacobiSum_associated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinJPrimary.jacobiSum_associated

/-- info: 'TDLean.Spectral.CEisensteinSupp2.supp2_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSupp2.supp2_iff

/-- info: 'TDLean.Spectral.CEisensteinSupp2.chiv_three' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSupp2.chiv_three

/-- info: 'TDLean.Spectral.CEisensteinSupp2.chiv_lam_solve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSupp2.chiv_lam_solve

/-- info: 'TDLean.Spectral.CEisensteinSupp2.toQA_ompow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSupp2.toQA_ompow

/-- info: 'TDLean.Spectral.CEisensteinSupp2.supp2_example_31' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSupp2.supp2_example_31

/-- info: 'TDLean.Spectral.CEulerProductZeta.zetaC_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductZeta.zetaC_nonzero

/-- info: 'TDLean.Spectral.CEulerProductZeta.cEF_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductZeta.cEF_lower

/-- info: 'TDLean.Spectral.CEulerProductZeta.zetaC_lower_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductZeta.zetaC_lower_sharp

/-- info: 'TDLean.Spectral.CEulerProductZeta.zetaSeries_ne_zero'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductZeta.zetaSeries_ne_zero'

/-- info: 'TDLean.Spectral.CEulerProductZeta.cgeom_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductZeta.cgeom_lower

/-- info: 'TDLean.Spectral.CharTailBound.Lc_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharTailBound.Lc_tail

/-- info: 'TDLean.Spectral.CharTailBound.Lchi1_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharTailBound.Lchi1_tail

/-- info: 'TDLean.Spectral.CharTailBound.Lchih_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharTailBound.Lchih_tail

/-- info: 'TDLean.Spectral.CharTailBound.Lchi1_tendsto_Icc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharTailBound.Lchi1_tendsto_Icc

/-- info: 'TDLean.Spectral.CharTailBound.Lchih_tendsto_Icc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharTailBound.Lchih_tendsto_Icc

/-- info: 'TDLean.Spectral.ErdosSelberg.selberg_Rabs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ErdosSelberg.selberg_Rabs

/-- info: 'TDLean.Spectral.ErdosSelberg.selberg_Rabs_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ErdosSelberg.selberg_Rabs_sharp

/-- info: 'TDLean.Spectral.ErdosSelberg.selberg_Rabs_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ErdosSelberg.selberg_Rabs_PNT

/-- info: 'TDLean.Spectral.ErdosSelberg.selberg_Rabs_of_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ErdosSelberg.selberg_Rabs_of_bound

/-- info: 'TDLean.Spectral.FourierConverge.fourier_pointwise' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConverge.fourier_pointwise

/-- info: 'TDLean.Spectral.FourierConverge.fourier_pointwise_on' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConverge.fourier_pointwise_on

/-- info: 'TDLean.Spectral.FourierConverge.integral_expand' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConverge.integral_expand

/-- info: 'TDLean.Spectral.FourierConverge.fourier_pointwise_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConverge.fourier_pointwise_integral

/-- info: 'TDLean.Spectral.FourierConverge.fourier_pointwise_cos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierConverge.fourier_pointwise_cos

/-- info: 'TDLean.Spectral.HyperbolaLower.B_ge_harm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaLower.B_ge_harm

/-- info: 'TDLean.Spectral.HyperbolaLower.B_diverges' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaLower.B_diverges

/-- info: 'TDLean.Spectral.HyperbolaLower.Bt_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaLower.Bt_tendsto_atTop

/-- info: 'TDLean.Spectral.HyperbolaLower.mulChar_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaLower.mulChar_tendsto_atTop

/-- info: 'TDLean.Spectral.MertensThirdThm.mertens_third' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdThm.mertens_third

/-- info: 'TDLean.Spectral.MertensThirdThm.P2_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdThm.P2_exists

/-- info: 'TDLean.Spectral.MertensThirdThm.prod_eq_exp_logProd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdThm.prod_eq_exp_logProd

/-- info: 'TDLean.Spectral.MertensThirdThm.mertens_third_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensThirdThm.mertens_third_converges

/-- info: 'TDLean.Spectral.NewmanPhiTerm.newman_phi_term' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanPhiTerm.newman_phi_term

/-- info: 'TDLean.Spectral.NewmanPhiTerm.newman_phi_term_laplace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanPhiTerm.newman_phi_term_laplace

/-- info: 'TDLean.Spectral.NewmanPhiTerm.newman_phi_term_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanPhiTerm.newman_phi_term_neg_logDeriv

/-- info: 'TDLean.Spectral.SelbergAverageSigned.frac_diff_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverageSigned.frac_diff_bound

/-- info: 'TDLean.Spectral.SelbergAverageSigned.selberg_average_signed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverageSigned.selberg_average_signed

/-- info: 'TDLean.Spectral.SelbergAverageSigned.selberg_average_signed_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergAverageSigned.selberg_average_signed_sharp

