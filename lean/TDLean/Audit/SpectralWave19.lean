/-
  TDLean.Audit.SpectralWave19 -- axiom guards for: Spectral theory -- wave 19 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CCharSumBound
import TDLean.Spectral.CCubicChar
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEulerProductConv
import TDLean.Spectral.CEulerReindexGen
import TDLean.Spectral.CRealCharPos
import TDLean.Spectral.FourierLocalize
import TDLean.Spectral.MertensSecondThm
import TDLean.Spectral.PhiCellRep
import TDLean.Spectral.QuadraticGaussSum
import TDLean.Spectral.SelbergPsiForm
import TDLean.Spectral.SelfPowerFixedCount

/-! ### Spectral theory -- wave 19 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CCharSumBound.PS_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCharSumBound.PS_bound

/-- info: 'TDLean.Spectral.CCharSumBound.PS_period' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCharSumBound.PS_period

/-- info: 'TDLean.Spectral.CCharSumBound.period_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCharSumBound.period_zero

/-- info: 'TDLean.Spectral.CCharSumBound.norm_sum_Icc_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCharSumBound.norm_sum_Icc_le

/-- info: 'TDLean.Spectral.CCubicChar.w_pow_third' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCubicChar.w_pow_third

/-- info: 'TDLean.Spectral.CCubicChar.chi3_cube' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCubicChar.chi3_cube

/-- info: 'TDLean.Spectral.CCubicChar.chi3_values' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCubicChar.chi3_values

/-- info: 'TDLean.Spectral.CCubicChar.cubic_gauss_sum_abs' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCubicChar.cubic_gauss_sum_abs

/-- info: 'TDLean.Spectral.CCubicChar.orderOf_chi3MC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCubicChar.orderOf_chi3MC

/-- info: 'TDLean.Spectral.CEisensteinNormJ.norm_Jsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinNormJ.norm_Jsum

/-- info: 'TDLean.Spectral.CEisensteinNormJ.K_gen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinNormJ.K_gen

/-- info: 'TDLean.Spectral.CEisensteinNormJ.cg_psi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinNormJ.cg_psi

/-- info: 'TDLean.Spectral.CEisensteinNormJ.Esum_swap' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinNormJ.Esum_swap

/-- info: 'TDLean.Spectral.CEisensteinNormJ.Jsum_eq_jacobiSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinNormJ.Jsum_eq_jacobiSum

/-- info: 'TDLean.Spectral.CEulerProductConv.cEF_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductConv.cEF_cv

/-- info: 'TDLean.Spectral.CEulerProductConv.cEF_tendsto_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductConv.cEF_tendsto_zetaSeries

/-- info: 'TDLean.Spectral.CEulerProductConv.cEF_diff_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductConv.cEF_diff_bound

/-- info: 'TDLean.Spectral.CEulerProductConv.cEF_eq_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerProductConv.cEF_eq_prod

/-- info: 'TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_gen

/-- info: 'TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_gen_finset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_gen_finset

/-- info: 'TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_mulChar' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEulerReindexGen.Ceuler_reindex_mulChar

/-- info: 'TDLean.Spectral.CRealCharPos.fchi_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCharPos.fchi_nonneg

/-- info: 'TDLean.Spectral.CRealCharPos.fchi_sq_ge1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCharPos.fchi_sq_ge1

/-- info: 'TDLean.Spectral.CRealCharPos.sum_divisors_mulChar_nonneg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCharPos.sum_divisors_mulChar_nonneg

/-- info: 'TDLean.Spectral.CRealCharPos.one_le_sum_divisors_mulChar_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCharPos.one_le_sum_divisors_mulChar_sq

/-- info: 'TDLean.Spectral.FourierLocalize.localization_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalize.localization_identity

/-- info: 'TDLean.Spectral.FourierLocalize.kernel_shift_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalize.kernel_shift_integral

/-- info: 'TDLean.Spectral.FourierLocalize.localization_identity_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalize.localization_identity_integral

/-- info: 'TDLean.Spectral.FourierLocalize.kernel_shift_integral_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalize.kernel_shift_integral_mathlib

/-- info: 'TDLean.Spectral.MertensSecondThm.mertens_second' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecondThm.mertens_second

/-- info: 'TDLean.Spectral.MertensSecondThm.mertens_second_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecondThm.mertens_second_converges

/-- info: 'TDLean.Spectral.MertensSecondThm.mertens_second_explicit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecondThm.mertens_second_explicit

/-- info: 'TDLean.Spectral.MertensSecondThm.primeRecip_abel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecondThm.primeRecip_abel

/-- info: 'TDLean.Spectral.PhiCellRep.phi_incr_rep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiCellRep.phi_incr_rep

/-- info: 'TDLean.Spectral.PhiCellRep.phi_cellint_rep' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiCellRep.phi_cellint_rep

/-- info: 'TDLean.Spectral.PhiCellRep.phi_cellint_rep_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiCellRep.phi_cellint_rep_integral

/-- info: 'TDLean.Spectral.PhiCellRep.phi_cellint_rep_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiCellRep.phi_cellint_rep_neg_logDeriv

/-- info: 'TDLean.Spectral.QuadraticGaussSum.gauss_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticGaussSum.gauss_sq

/-- info: 'TDLean.Spectral.QuadraticGaussSum.quadratic_gauss_sum_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticGaussSum.quadratic_gauss_sum_sq

/-- info: 'TDLean.Spectral.QuadraticGaussSum.gauss_sq_sign' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticGaussSum.gauss_sq_sign

/-- info: 'TDLean.Spectral.QuadraticGaussSum.dchar_quadratic_eq_legendreSym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticGaussSum.dchar_quadratic_eq_legendreSym

/-- info: 'TDLean.Spectral.QuadraticGaussSum.gauss_sq_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticGaussSum.gauss_sq_mathlib

/-- info: 'TDLean.Spectral.SelbergPsiForm.Psiform_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPsiForm.Psiform_bound

/-- info: 'TDLean.Spectral.SelbergPsiForm.selberg_inequality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPsiForm.selberg_inequality

/-- info: 'TDLean.Spectral.SelbergPsiForm.selberg_psi_form_rocq_route' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPsiForm.selberg_psi_form_rocq_route

/-- info: 'TDLean.Spectral.SelbergPsiForm.selberg_inequality_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergPsiForm.selberg_inequality_sharp

/-- info: 'TDLean.Spectral.SelfPowerFixedCount.self_power_fixed_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerFixedCount.self_power_fixed_count

/-- info: 'TDLean.Spectral.SelfPowerFixedCount.nfix_sandwich' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerFixedCount.nfix_sandwich

/-- info: 'TDLean.Spectral.SelfPowerFixedCount.nfix_eq_card_zmod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerFixedCount.nfix_eq_card_zmod

/-- info: 'TDLean.Spectral.SelfPowerFixedCount.nfix_11_13_17' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelfPowerFixedCount.nfix_11_13_17

