/-
  TDLean.Audit.SpectralWave26 -- axiom guards for: Spectral theory -- wave 26 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinRelA
import TDLean.Spectral.CLHolo1
import TDLean.Spectral.CLLineTools
import TDLean.Spectral.CTwistedEuler
import TDLean.Spectral.CVonMangoldtLChi
import TDLean.Spectral.ClosedSystems
import TDLean.Spectral.MellinTail
import TDLean.Spectral.OddTower
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.TowerConstruction
import TDLean.Spectral.ZetaPoleCancel
import TDLean.Spectral.four_fundamental_forces

/-! ### Spectral theory -- wave 26 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinRelA.relation_A' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRelA.relation_A

/-- info: 'TDLean.Spectral.CEisensteinRelA.relation_A_toQA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRelA.relation_A_toQA

/-- info: 'TDLean.Spectral.CEisensteinRelA.frob_target' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRelA.frob_target

/-- info: 'TDLean.Spectral.CEisensteinRelA.tq_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRelA.tq_iff

/-- info: 'TDLean.Spectral.CEisensteinRelA.theta_ndvd_SJ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRelA.theta_ndvd_SJ

/-- info: 'TDLean.Spectral.CLHolo1.Lpart_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo1.Lpart_holo

/-- info: 'TDLean.Spectral.CLHolo1.LFun_series' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo1.LFun_series

/-- info: 'TDLean.Spectral.CLHolo1.LFun_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo1.LFun_unique

/-- info: 'TDLean.Spectral.CLHolo1.LFun_eq_LC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo1.LFun_eq_LC

/-- info: 'TDLean.Spectral.CLHolo1.Lpart_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLHolo1.Lpart_differentiable

/-- info: 'TDLean.Spectral.CLLineTools.L_mod_le_zeta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineTools.L_mod_le_zeta

/-- info: 'TDLean.Spectral.CLLineTools.tfo_contradiction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineTools.tfo_contradiction

/-- info: 'TDLean.Spectral.CLLineTools.dchar_index_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineTools.dchar_index_mod

/-- info: 'TDLean.Spectral.CLLineTools.norm_LC_le_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLLineTools.norm_LC_le_zetaSeries

/-- info: 'TDLean.Spectral.CTwistedEuler.dirichlet_L_euler_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedEuler.dirichlet_L_euler_product

/-- info: 'TDLean.Spectral.CTwistedEuler.euler_product_dirichletCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedEuler.euler_product_dirichletCharacter

/-- info: 'TDLean.Spectral.CTwistedEuler.LC_ne_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedEuler.LC_ne_zero

/-- info: 'TDLean.Spectral.CTwistedEuler.tsum_dirichletCharacter_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedEuler.tsum_dirichletCharacter_ne_zero

/-- info: 'TDLean.Spectral.CVonMangoldtLChi.phi_L_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtLChi.phi_L_eq

/-- info: 'TDLean.Spectral.CVonMangoldtLChi.hasSum_deriv_LC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtLChi.hasSum_deriv_LC

/-- info: 'TDLean.Spectral.CVonMangoldtLChi.Phichi_mul_LC_eq_neg_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtLChi.Phichi_mul_LC_eq_neg_deriv

/-- info: 'TDLean.Spectral.CVonMangoldtLChi.Phichi_eq_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtLChi.Phichi_eq_neg_logDeriv

/-- info: 'TDLean.Spectral.CVonMangoldtLChi.vonMangoldt_dcharMC_eq_neg_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtLChi.vonMangoldt_dcharMC_eq_neg_logDeriv

/-- info: 'TDLean.Spectral.MellinTail.Psi_power_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTail.Psi_power_bound

/-- info: 'TDLean.Spectral.MellinTail.T_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTail.T_exists

/-- info: 'TDLean.Spectral.MellinTail.T_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTail.T_spec

/-- info: 'TDLean.Spectral.MellinTail.T_eq_psiNat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTail.T_eq_psiNat

/-- info: 'TDLean.Spectral.ThetaDerivMajorant.dtheta_term_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDerivMajorant.dtheta_term_bound

/-- info: 'TDLean.Spectral.ThetaDerivMajorant.dtheta2_term_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDerivMajorant.dtheta2_term_bound

/-- info: 'TDLean.Spectral.ThetaDerivMajorant.xterm2_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDerivMajorant.xterm2_bound

/-- info: 'TDLean.Spectral.ThetaDerivMajorant.sharp_tail2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDerivMajorant.sharp_tail2

/-- info: 'TDLean.Spectral.ThetaDerivMajorant.hasDerivAt_Psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaDerivMajorant.hasDerivAt_Psi

/-- info: 'TDLean.Spectral.ThetaTailSharp.Psi_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailSharp.Psi_sharp

/-- info: 'TDLean.Spectral.ThetaTailSharp.theta_partial_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailSharp.theta_partial_sharp

/-- info: 'TDLean.Spectral.ThetaTailSharp.theta_term_tail_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailSharp.theta_term_tail_le

/-- info: 'TDLean.Spectral.ThetaTailSharp.tendsto_Psi_sub_mul_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailSharp.tendsto_Psi_sub_mul_exp

/-- info: 'TDLean.Spectral.ThetaTailSharp.Psi_sharp_numeric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailSharp.Psi_sharp_numeric

/-- info: 'TDLean.Spectral.ZetaPoleCancel.phi_minus_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel.phi_minus_holo

/-- info: 'TDLean.Spectral.ZetaPoleCancel.phi_minus_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel.phi_minus_eq

/-- info: 'TDLean.Spectral.ZetaPoleCancel.PhiMinus_eq_logDeriv_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel.PhiMinus_eq_logDeriv_sub

/-- info: 'TDLean.Spectral.ZetaPoleCancel.tendsto_PhiMinus_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel.tendsto_PhiMinus_one

/-- info: 'TDLean.Spectral.ZetaPoleCancel.PhiMinus_not_continuousAt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaPoleCancel.PhiMinus_not_continuousAt_one

/-- info: 'TDLean.Spectral.ClosedSystems.terminal_universal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ClosedSystems.terminal_universal

/-- info: 'TDLean.Spectral.ClosedSystems.terminal_morphism_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ClosedSystems.terminal_morphism_unique

/-- info: 'TDLean.Spectral.ClosedSystems.terminalCS_isTerminal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ClosedSystems.terminalCS_isTerminal

/-- info: 'TDLean.Spectral.TowerConstruction.TOWER_CONSTRUCTION' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TowerConstruction.TOWER_CONSTRUCTION

/-- info: 'TDLean.Spectral.TowerConstruction.tower_succ_eq_one' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TowerConstruction.tower_succ_eq_one

/-- info: 'TDLean.Spectral.TowerConstruction.tower_limit_eq_godelianOne_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TowerConstruction.tower_limit_eq_godelianOne_iff

/-- info: 'TDLean.Spectral.TowerConstruction.tower_limit_ne_godelianOne_empty' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TowerConstruction.tower_limit_ne_godelianOne_empty

/-- info: 'TDLean.Spectral.OddTower.ODD_TOWER' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OddTower.ODD_TOWER

/-- info: 'TDLean.Spectral.OddTower.sym3MulEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OddTower.sym3MulEquiv

/-- info: 'TDLean.Spectral.OddTower.formal7_map_not_involutive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OddTower.formal7_map_not_involutive

/-- info: 'TDLean.Spectral.OddTower.formal7_not_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OddTower.formal7_not_assoc

/-- info: 'TDLean.Spectral.OddTower.halfstepEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OddTower.halfstepEquiv

/-- info: 'TDLean.Spectral.four_fundamental_forces.force_is_curvature' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.four_fundamental_forces.force_is_curvature

/-- info: 'TDLean.Spectral.four_fundamental_forces.force_quantum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.four_fundamental_forces.force_quantum

/-- info: 'TDLean.Spectral.four_fundamental_forces.exists_has_mass_gap_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.four_fundamental_forces.exists_has_mass_gap_iff

/-- info: 'TDLean.Spectral.four_fundamental_forces.has_mass_gap_min' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.four_fundamental_forces.has_mass_gap_min

