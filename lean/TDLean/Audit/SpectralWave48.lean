/-
  TDLean.Audit.SpectralWave48 -- axiom guards for: Spectral theory -- wave 48 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BfnUniform
import TDLean.Spectral.CDirichletAP
import TDLean.Spectral.MoreZeros
import TDLean.Spectral.NewmanGN
import TDLean.Spectral.XiHadamardLocal
import TDLean.Spectral.ZetaZeroFree

/-! ### Spectral theory -- wave 48 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CDirichletAP.dirichlet_arithmetic_progression' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletAP.dirichlet_arithmetic_progression

/-- info: 'TDLean.Spectral.CDirichletAP.dirichlet_ap_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletAP.dirichlet_ap_infinite

/-- info: 'TDLean.Spectral.CDirichletAP.dirichlet_ap_modEq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletAP.dirichlet_ap_modEq

/-- info: 'TDLean.Spectral.CDirichletAP.class_sum_diverges_and_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletAP.class_sum_diverges_and_tendsto

/-- info: 'TDLean.Spectral.BfnUniform.BfnT_ne0_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BfnUniform.BfnT_ne0_unif

/-- info: 'TDLean.Spectral.BfnUniform.zF_ne0_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BfnUniform.zF_ne0_unif

/-- info: 'TDLean.Spectral.BfnUniform.zetaPoleFactor_ne0_unif' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BfnUniform.zetaPoleFactor_ne0_unif

/-- info: 'TDLean.Spectral.BfnUniform.gext_holo_strip_gNewman' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BfnUniform.gext_holo_strip_gNewman

/-- info: 'TDLean.Spectral.ZetaZeroFree.zeta_zero_free_nontrivial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroFree.zeta_zero_free_nontrivial

/-- info: 'TDLean.Spectral.ZetaZeroFree.zeta_zero_free_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroFree.zeta_zero_free_zetaCont

/-- info: 'TDLean.Spectral.ZetaZeroFree.zeta_zero_free_log9' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroFree.zeta_zero_free_log9

/-- info: 'TDLean.Spectral.ZetaZeroFree.zeta_zero_free_region' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroFree.zeta_zero_free_region

/-- info: 'TDLean.Spectral.ZetaZeroFree.XiC_zero_free_two_sided' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaZeroFree.XiC_zero_free_two_sided

/-- info: 'TDLean.Spectral.NewmanGN.gN_eq_gext' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGN.gN_eq_gext

/-- info: 'TDLean.Spectral.NewmanGN.gN_eq_gNewman'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGN.gN_eq_gNewman'

/-- info: 'TDLean.Spectral.NewmanGN.tendsto_gT_gN' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGN.tendsto_gT_gN

/-- info: 'TDLean.Spectral.NewmanGN.gN_zero_eq_gext' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanGN.gN_zero_eq_gext

/-- info: 'TDLean.Spectral.MoreZeros.Zfun_signs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MoreZeros.Zfun_signs

/-- info: 'TDLean.Spectral.MoreZeros.zeros_26_49' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MoreZeros.zeros_26_49

/-- info: 'TDLean.Spectral.MoreZeros.nine_le_encard_zeros' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MoreZeros.nine_le_encard_zeros

/-- info: 'TDLean.Spectral.MoreZeros.xir_49_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MoreZeros.xir_49_neg

/-- info: 'TDLean.Spectral.XiHadamardLocal.xi_hadamard_local' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardLocal.xi_hadamard_local

/-- info: 'TDLean.Spectral.XiHadamardLocal.local_H_eq_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardLocal.local_H_eq_exp

/-- info: 'TDLean.Spectral.XiHadamardLocal.xi_hadamard_global' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardLocal.xi_hadamard_global

/-- info: 'TDLean.Spectral.XiHadamardLocal.Pinf_eq_hadProd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiHadamardLocal.Pinf_eq_hadProd

