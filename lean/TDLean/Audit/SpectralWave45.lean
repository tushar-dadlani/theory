/-
  TDLean.Audit.SpectralWave45 -- axiom guards for: Spectral theory -- wave 45 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CClassPartial
import TDLean.Spectral.CLPhiBounded
import TDLean.Spectral.CListProdBound
import TDLean.Spectral.CriticalDepth
import TDLean.Spectral.ExplicitFormulaXiZetaBridge
import TDLean.Spectral.GammaArg
import TDLean.Spectral.XiInfinitelyManyZeros
import TDLean.Spectral.XiProdLimit
import TDLean.Spectral.XiTailProd
import TDLean.Spectral.ZetaWindowCount

/-! ### Spectral theory -- wave 45 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CClassPartial.primes_modEq_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassPartial.primes_modEq_infinite

/-- info: 'TDLean.Spectral.CClassPartial.setOf_prime_and_eq_mod_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassPartial.setOf_prime_and_eq_mod_infinite

/-- info: 'TDLean.Spectral.CClassPartial.class_sum_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassPartial.class_sum_tendsto_atTop

/-- info: 'TDLean.Spectral.CClassPartial.class_partial_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassPartial.class_partial_identity

/-- info: 'TDLean.Spectral.CLPhiBounded.Phi_bounded' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiBounded.Phi_bounded

/-- info: 'TDLean.Spectral.CLPhiBounded.Phichi_tendsto_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiBounded.Phichi_tendsto_real

/-- info: 'TDLean.Spectral.CLPhiBounded.dtm_partial_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiBounded.dtm_partial_bound

/-- info: 'TDLean.Spectral.CLPhiBounded.L_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhiBounded.L_lower

/-- info: 'TDLean.Spectral.CListProdBound.prodR_le_Wlist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListProdBound.prodR_le_Wlist

/-- info: 'TDLean.Spectral.CListProdBound.prodR_eq_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListProdBound.prodR_eq_prod

/-- info: 'TDLean.Spectral.CListProdBound.Wlist_filter_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListProdBound.Wlist_filter_split

/-- info: 'TDLean.Spectral.CListProdBound.pow_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListProdBound.pow_exp

/-- info: 'TDLean.Spectral.CriticalDepth.RH_iff_depth_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalDepth.RH_iff_depth_zero

/-- info: 'TDLean.Spectral.CriticalDepth.logitOrderIso' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalDepth.logitOrderIso

/-- info: 'TDLean.Spectral.CriticalDepth.expit_eq_sigmoid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalDepth.expit_eq_sigmoid

/-- info: 'TDLean.Spectral.CriticalDepth.zero_free_iff_depth_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CriticalDepth.zero_free_iff_depth_bound

/-- info: 'TDLean.Spectral.ExplicitFormulaXiZetaBridge.prefac_logderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiZetaBridge.prefac_logderiv

/-- info: 'TDLean.Spectral.ExplicitFormulaXiZetaBridge.archexp_logderiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiZetaBridge.archexp_logderiv

/-- info: 'TDLean.Spectral.ExplicitFormulaXiZetaBridge.logDeriv_zetaCont_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExplicitFormulaXiZetaBridge.logDeriv_zetaCont_eq

/-- info: 'TDLean.Spectral.GammaArg.dir_GammaC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaArg.dir_GammaC

/-- info: 'TDLean.Spectral.GammaArg.Uvec_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaArg.Uvec_eq

/-- info: 'TDLean.Spectral.GammaArg.xir_polar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaArg.xir_polar

/-- info: 'TDLean.Spectral.GammaArg.theta_eq_arg_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaArg.theta_eq_arg_Gamma

/-- info: 'TDLean.Spectral.ZetaWindowCount.zF_zero_refl1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaWindowCount.zF_zero_refl1

/-- info: 'TDLean.Spectral.ZetaWindowCount.halve_count_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaWindowCount.halve_count_R

/-- info: 'TDLean.Spectral.ZetaWindowCount.zeta_window_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaWindowCount.zeta_window_count

/-- info: 'TDLean.Spectral.ZetaWindowCount.window_finite_ncard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaWindowCount.window_finite_ncard

/-- info: 'TDLean.Spectral.ZetaWindowCount.window_14_15_nonempty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaWindowCount.window_14_15_nonempty

/-- info: 'TDLean.Spectral.XiInfinitelyManyZeros.xi_zeros_unbounded_modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiInfinitelyManyZeros.xi_zeros_unbounded_modulus

/-- info: 'TDLean.Spectral.XiInfinitelyManyZeros.xi_zero_outside' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiInfinitelyManyZeros.xi_zero_outside

/-- info: 'TDLean.Spectral.XiInfinitelyManyZeros.xi_zeros_not_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiInfinitelyManyZeros.xi_zeros_not_bounded

/-- info: 'TDLean.Spectral.XiInfinitelyManyZeros.eventually_dominates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiInfinitelyManyZeros.eventually_dominates

/-- info: 'TDLean.Spectral.XiInfinitelyManyZeros.xi_zero_outside_zeroEnum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiInfinitelyManyZeros.xi_zero_outside_zeroEnum

/-- info: 'TDLean.Spectral.XiProdLimit.hadamard_prod_ne0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLimit.hadamard_prod_ne0

/-- info: 'TDLean.Spectral.XiProdLimit.Hseq_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLimit.Hseq_cv

/-- info: 'TDLean.Spectral.XiProdLimit.Hseq_limit_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLimit.Hseq_limit_eq

/-- info: 'TDLean.Spectral.XiProdLimit.Hseq_tendsto_hadamard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiProdLimit.Hseq_tendsto_hadamard

/-- info: 'TDLean.Spectral.XiTailProd.tail_prod_near1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTailProd.tail_prod_near1

/-- info: 'TDLean.Spectral.XiTailProd.tail_prod_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTailProd.tail_prod_ge

/-- info: 'TDLean.Spectral.XiTailProd.tail_prod_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTailProd.tail_prod_unif

/-- info: 'TDLean.Spectral.XiTailProd.hadProd_head_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTailProd.hadProd_head_tail

/-- info: 'TDLean.Spectral.XiTailProd.tail_tendstoUniformlyOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTailProd.tail_tendstoUniformlyOn

