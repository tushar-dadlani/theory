/-
  TDLean.Audit.SpectralWave43 -- axiom guards for: Spectral theory -- wave 43 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CLLineNonzero
import TDLean.Spectral.CLLogDeriv
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.XiHadamardProd
import TDLean.Spectral.XiLxiMajor
import TDLean.Spectral.XiZeroModulus
import TDLean.Spectral.ZetaNeg17

/-! ### Spectral theory -- wave 43 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.GammaCNe0.GammaC_ne0_final' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCNe0.GammaC_ne0_final

/-- info: 'TDLean.Spectral.GammaCNe0.XiC_zero_iff_zetaC_zero_final' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCNe0.XiC_zero_iff_zetaC_zero_final

/-- info: 'TDLean.Spectral.GammaCNe0.XiC_zero_iff_zetaC_zero_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCNe0.XiC_zero_iff_zetaC_zero_strip

/-- info: 'TDLean.Spectral.GammaCNe0.Pc_final_eq_inv_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCNe0.Pc_final_eq_inv_Gamma

/-- info: 'TDLean.Spectral.GammaCNe0.GammaC_mul_Pc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaCNe0.GammaC_mul_Pc

/-- info: 'TDLean.Spectral.ZetaNeg17.zeta_ext_neg17' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg17.zeta_ext_neg17

/-- info: 'TDLean.Spectral.ZetaNeg17.zetaFE_neg17' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg17.zetaFE_neg17

/-- info: 'TDLean.Spectral.ZetaNeg17.zeta_ext_neg17_bernoulli' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg17.zeta_ext_neg17_bernoulli

/-- info: 'TDLean.Spectral.ZetaNeg17.GamH_neg_17half_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg17.GamH_neg_17half_Gamma

/-- info: 'TDLean.Spectral.ZetaNeg17.Gam_9_Gamma' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaNeg17.Gam_9_Gamma

/-- info: 'TDLean.Spectral.CLLineNonzero.LFun_line_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineNonzero.LFun_line_nonzero

/-- info: 'TDLean.Spectral.CLLineNonzero.LFun_line_nonzero_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineNonzero.LFun_line_nonzero_all

/-- info: 'TDLean.Spectral.CLLineNonzero.LFun_ne_zero_of_one_le_re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineNonzero.LFun_ne_zero_of_one_le_re

/-- info: 'TDLean.Spectral.CLLineNonzero.dirichletCharacter_line_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineNonzero.dirichletCharacter_line_ne_zero

/-- info: 'TDLean.Spectral.CLLineNonzero.exists_tendsto_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineNonzero.exists_tendsto_ne_zero

/-- info: 'TDLean.Spectral.CLLogDeriv.LFun_logderiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLogDeriv.LFun_logderiv

/-- info: 'TDLean.Spectral.CLLogDeriv.Ldterm_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLogDeriv.Ldterm_cv

/-- info: 'TDLean.Spectral.CLLogDeriv.logDeriv_LFun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLogDeriv.logDeriv_LFun

/-- info: 'TDLean.Spectral.CLLogDeriv.Phichi_eq_neg_logDeriv_LFun' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLogDeriv.Phichi_eq_neg_logDeriv_LFun

/-- info: 'TDLean.Spectral.XiHadamardProd.hadamard_prod_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardProd.hadamard_prod_cv

/-- info: 'TDLean.Spectral.XiHadamardProd.hadProd_hasProdLocallyUniformlyOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardProd.hadProd_hasProdLocallyUniformlyOn

/-- info: 'TDLean.Spectral.XiHadamardProd.hadProd_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardProd.hadProd_differentiable

/-- info: 'TDLean.Spectral.XiHadamardProd.hadProd_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardProd.hadProd_eq_zero_iff

/-- info: 'TDLean.Spectral.XiHadamardProd.xi_eq_hadProd_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardProd.xi_eq_hadProd_mul

/-- info: 'TDLean.Spectral.XiLxiMajor.Lxi_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLxiMajor.Lxi_le

/-- info: 'TDLean.Spectral.XiLxiMajor.Lxi_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLxiMajor.Lxi_mono

/-- info: 'TDLean.Spectral.XiLxiMajor.Lsh_subquad' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLxiMajor.Lsh_subquad

/-- info: 'TDLean.Spectral.XiLxiMajor.Lxi_strictMonoOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLxiMajor.Lxi_strictMonoOn

/-- info: 'TDLean.Spectral.XiLxiMajor.Lsh_isLittleO' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiLxiMajor.Lsh_isLittleO

/-- info: 'TDLean.Spectral.XiZeroModulus.xi_zero_modulus_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroModulus.xi_zero_modulus_lower

/-- info: 'TDLean.Spectral.XiZeroModulus.enum_modulus_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroModulus.enum_modulus_lower

/-- info: 'TDLean.Spectral.XiZeroModulus.xi_zero_modulus_gt_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroModulus.xi_zero_modulus_gt_two

/-- info: 'TDLean.Spectral.XiZeroModulus.enum_Hlow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiZeroModulus.enum_Hlow

