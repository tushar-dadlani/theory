/-
  TDLean.Audit.SpectralWave47 -- axiom guards for: Spectral theory -- wave 47 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CClassLimit
import TDLean.Spectral.CheapSign
import TDLean.Spectral.DigammaBound
import TDLean.Spectral.NewmanGExt
import TDLean.Spectral.ThirdZeroCheap
import TDLean.Spectral.XiBubBound
import TDLean.Spectral.XiGseqSkolem
import TDLean.Spectral.XiHcofCoh
import TDLean.Spectral.XiHlowRelax
import TDLean.Spectral.XiTMSelect
import TDLean.Spectral.ZeroFreeRegion

/-! ### Spectral theory -- wave 47 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CClassLimit.class_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassLimit.class_cv

/-- info: 'TDLean.Spectral.CClassLimit.class_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassLimit.class_lower

/-- info: 'TDLean.Spectral.CClassLimit.Cinf_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassLimit.Cinf_tendsto_atTop

/-- info: 'TDLean.Spectral.CClassLimit.class_lower_uniform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClassLimit.class_lower_uniform

/-- info: 'TDLean.Spectral.CheapSign.xir_neg_cheap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CheapSign.xir_neg_cheap

/-- info: 'TDLean.Spectral.CheapSign.xir_pos_cheap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CheapSign.xir_pos_cheap

/-- info: 'TDLean.Spectral.CheapSign.xir_10_pos_cheap' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CheapSign.xir_10_pos_cheap

/-- info: 'TDLean.Spectral.CheapSign.Zfun_10_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CheapSign.Zfun_10_le

/-- info: 'TDLean.Spectral.DigammaBound.digamma_Re_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaBound.digamma_Re_bound

/-- info: 'TDLean.Spectral.DigammaBound.digamma_half_log_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaBound.digamma_half_log_bound

/-- info: 'TDLean.Spectral.DigammaBound.re_logDeriv_Gamma_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaBound.re_logDeriv_Gamma_le

/-- info: 'TDLean.Spectral.DigammaBound.re_logDeriv_Gamma_half_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DigammaBound.re_logDeriv_Gamma_half_le

/-- info: 'TDLean.Spectral.NewmanGExt.gext_holo_re_ge0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGExt.gext_holo_re_ge0

/-- info: 'TDLean.Spectral.NewmanGExt.gext_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGExt.gext_eq

/-- info: 'TDLean.Spectral.NewmanGExt.gext_eq_gNewman' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGExt.gext_eq_gNewman

/-- info: 'TDLean.Spectral.NewmanGExt.gext_eq_laplace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGExt.gext_eq_laplace

/-- info: 'TDLean.Spectral.NewmanGExt.differentiableOn_gext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGExt.differentiableOn_gext

/-- info: 'TDLean.Spectral.ThirdZeroCheap.chk26' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroCheap.chk26

/-- info: 'TDLean.Spectral.ThirdZeroCheap.xir_26_neg_cheap' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroCheap.xir_26_neg_cheap

/-- info: 'TDLean.Spectral.ThirdZeroCheap.Zfun_26_ge_half' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroCheap.Zfun_26_ge_half

/-- info: 'TDLean.Spectral.ThirdZeroCheap.half_le_norm_zeta_26' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroCheap.half_le_norm_zeta_26

/-- info: 'TDLean.Spectral.XiBubBound.negLBexp_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiBubBound.negLBexp_bound

/-- info: 'TDLean.Spectral.XiBubBound.lnBxi_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiBubBound.lnBxi_le

/-- info: 'TDLean.Spectral.XiBubBound.Bxi_nonneg_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiBubBound.Bxi_nonneg_false

/-- info: 'TDLean.Spectral.XiBubBound.hadProd_lower_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiBubBound.hadProd_lower_circle

/-- info: 'TDLean.Spectral.XiBubBound.SubQuad_Cu_rln2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiBubBound.SubQuad_Cu_rln2

/-- info: 'TDLean.Spectral.XiGseqSkolem.ZeroEnum_to_ZeroEnumG' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGseqSkolem.ZeroEnum_to_ZeroEnumG

/-- info: 'TDLean.Spectral.XiGseqSkolem.cofval_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGseqSkolem.cofval_spec

/-- info: 'TDLean.Spectral.XiGseqSkolem.cofval_eq_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGseqSkolem.cofval_eq_div

/-- info: 'TDLean.Spectral.XiGseqSkolem.zeroEnumG_xiEnum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiGseqSkolem.zeroEnumG_xiEnum

/-- info: 'TDLean.Spectral.XiHcofCoh.Hcof_coh' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcofCoh.Hcof_coh

/-- info: 'TDLean.Spectral.XiHcofCoh.TM_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcofCoh.TM_split

/-- info: 'TDLean.Spectral.XiHcofCoh.Hcof_TM_indep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcofCoh.Hcof_TM_indep

/-- info: 'TDLean.Spectral.XiHcofCoh.Hcof_eq_exp_mul_TM' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcofCoh.Hcof_eq_exp_mul_TM

/-- info: 'TDLean.Spectral.XiHcofCoh.Hcof_TM_eq_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHcofCoh.Hcof_TM_eq_exp

/-- info: 'TDLean.Spectral.XiHlowRelax.Efac_dev_le_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlowRelax.Efac_dev_le_gen

/-- info: 'TDLean.Spectral.XiHlowRelax.xi_sum_inv_sq_r0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlowRelax.xi_sum_inv_sq_r0

/-- info: 'TDLean.Spectral.XiHlowRelax.hadamard_prod_cv_m' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlowRelax.hadamard_prod_cv_m

/-- info: 'TDLean.Spectral.XiHlowRelax.KRm_le_KR' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlowRelax.KRm_le_KR

/-- info: 'TDLean.Spectral.XiHlowRelax.hadamard_prod_m_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHlowRelax.hadamard_prod_m_tendsto

/-- info: 'TDLean.Spectral.XiTMSelect.TM_ne0_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMSelect.TM_ne0_disk

/-- info: 'TDLean.Spectral.XiTMSelect.Msel_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMSelect.Msel_spec

/-- info: 'TDLean.Spectral.XiTMSelect.TM_Msel_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMSelect.TM_Msel_ne0

/-- info: 'TDLean.Spectral.XiTMSelect.hadProd_Msel_ne0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMSelect.hadProd_Msel_ne0

/-- info: 'TDLean.Spectral.XiTMSelect.Msel_tail_norm_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiTMSelect.Msel_tail_norm_ge

/-- info: 'TDLean.Spectral.ZeroFreeRegion.region_of_zero'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeRegion.region_of_zero'

/-- info: 'TDLean.Spectral.ZeroFreeRegion.depth_of_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeRegion.depth_of_zero

/-- info: 'TDLean.Spectral.ZeroFreeRegion.region_of_zero_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeRegion.region_of_zero_zetaCont

/-- info: 'TDLean.Spectral.ZeroFreeRegion.region_hyps_of_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeRegion.region_hyps_of_zero

/-- info: 'TDLean.Spectral.ZeroFreeRegion.region_of_zero'_nonvacuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeRegion.region_of_zero'_nonvacuous

