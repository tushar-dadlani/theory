/-
  TDLean.Audit.SpectralWave35 -- axiom guards for: Spectral theory -- wave 35 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.BaselZeta10Value
import TDLean.Spectral.CIdentityProp
import TDLean.Spectral.CIdentityRealDom
import TDLean.Spectral.CLoopCofactor
import TDLean.Spectral.CMoreraDisk
import TDLean.Spectral.CScaledDisk
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.FirstZeroBridge
import TDLean.Spectral.FirstZeroChk10
import TDLean.Spectral.FirstZeroChk16
import TDLean.Spectral.GammaContinuity
import TDLean.Spectral.GammaHalf
import TDLean.Spectral.JensenCountDisk
import TDLean.Spectral.RatioLimit
import TDLean.Spectral.SecondZeroChk22
import TDLean.Spectral.ThirdZeroChk26
import TDLean.Spectral.WeylWinding
import TDLean.Spectral.ZetaSBounds

/-! ### Spectral theory -- wave 35 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta10Value.zeta_cont_10' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10Value.zeta_cont_10

/-- info: 'TDLean.Spectral.BaselZeta10Value.zpart10_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10Value.zpart10_bounds

/-- info: 'TDLean.Spectral.BaselZeta10Value.zpart10_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10Value.zpart10_cv

/-- info: 'TDLean.Spectral.BaselZeta10Value.zetaCont_ten' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10Value.zetaCont_ten

/-- info: 'TDLean.Spectral.CIdentityProp.identity_propagate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityProp.identity_propagate

/-- info: 'TDLean.Spectral.CIdentityProp.deriv_zero_on_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityProp.deriv_zero_on_open

/-- info: 'TDLean.Spectral.CIdentityProp.chain_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityProp.chain_eq_zero

/-- info: 'TDLean.Spectral.CIdentityProp.eqOn_zero_of_iteratedDeriv_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityProp.eqOn_zero_of_iteratedDeriv_eq_zero

/-- info: 'TDLean.Spectral.CIdentityRealDom.identity_on_disk_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityRealDom.identity_on_disk_D

/-- info: 'TDLean.Spectral.CIdentityRealDom.chain_vanishes_real_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityRealDom.chain_vanishes_real_D

/-- info: 'TDLean.Spectral.CIdentityRealDom.identity_on_ball_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityRealDom.identity_on_ball_D

/-- info: 'TDLean.Spectral.CIdentityRealDom.eqOn_zero_of_eq_zero_on_real_interval' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIdentityRealDom.eqOn_zero_of_eq_zero_on_real_interval

/-- info: 'TDLean.Spectral.CLoopCofactor.rect_loop_region' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLoopCofactor.rect_loop_region

/-- info: 'TDLean.Spectral.CLoopCofactor.rect_loop_axis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLoopCofactor.rect_loop_axis

/-- info: 'TDLean.Spectral.CLoopCofactor.cofactor_logderiv_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLoopCofactor.cofactor_logderiv_holo

/-- info: 'TDLean.Spectral.CLoopCofactor.rect_loop_region_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLoopCofactor.rect_loop_region_mathlib

/-- info: 'TDLean.Spectral.CLoopCofactor.logDeriv_differentiableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLoopCofactor.logDeriv_differentiableOn

/-- info: 'TDLean.Spectral.ZetaSBounds.zetaS_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSBounds.zetaS_bounds

/-- info: 'TDLean.Spectral.ZetaSBounds.zetaS_bounds_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSBounds.zetaS_bounds_zetaCont

/-- info: 'TDLean.Spectral.ZetaSBounds.zetaCont_two_add_I_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSBounds.zetaCont_two_add_I_bounds

/-- info: 'TDLean.Spectral.ZetaSBounds.zetaCont_two_add_I_im_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSBounds.zetaCont_two_add_I_im_neg

/-- info: 'TDLean.Spectral.CMoreraDisk.unif_limit_holo_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMoreraDisk.unif_limit_holo_disk

/-- info: 'TDLean.Spectral.CMoreraDisk.unif_limit_holo_disk_ball' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMoreraDisk.unif_limit_holo_disk_ball

/-- info: 'TDLean.Spectral.CMoreraDisk.unif_limit_holo_of_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMoreraDisk.unif_limit_holo_of_disk

/-- info: 'TDLean.Spectral.CScaledDisk.tower_vanish_from_local' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CScaledDisk.tower_vanish_from_local

/-- info: 'TDLean.Spectral.CScaledDisk.scaled_disk_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CScaledDisk.scaled_disk_zero

/-- info: 'TDLean.Spectral.CScaledDisk.halfplane_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CScaledDisk.halfplane_zero

/-- info: 'TDLean.Spectral.CZeroListFactor.DivBy_distinct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroListFactor.DivBy_distinct

/-- info: 'TDLean.Spectral.CZeroListFactor.DivBy_distinct_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroListFactor.DivBy_distinct_open

/-- info: 'TDLean.Spectral.CZeroListFactor.disk_holo_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroListFactor.disk_holo_iff

/-- info: 'TDLean.Spectral.CZeroListFactor.ptcont_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeroListFactor.ptcont_iff

/-- info: 'TDLean.Spectral.GammaContinuity.gam_shift_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaContinuity.gam_shift_bounds

/-- info: 'TDLean.Spectral.GammaContinuity.Gamma_one_add_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaContinuity.Gamma_one_add_bounds

/-- info: 'TDLean.Spectral.GammaContinuity.gam_shift_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaContinuity.gam_shift_cont

/-- info: 'TDLean.Spectral.GammaContinuity.zeta_ext_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaContinuity.zeta_ext_zero

/-- info: 'TDLean.Spectral.GammaHalf.Gam_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaHalf.Gam_half

/-- info: 'TDLean.Spectral.GammaHalf.Gamma_one_half_eq'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaHalf.Gamma_one_half_eq'

/-- info: 'TDLean.Spectral.GammaHalf.gtail_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaHalf.gtail_half

/-- info: 'TDLean.Spectral.GammaHalf.zeta_neg1_unconditional' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaHalf.zeta_neg1_unconditional

/-- info: 'TDLean.Spectral.FirstZeroBridge.msum_encl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroBridge.msum_encl

/-- info: 'TDLean.Spectral.FirstZeroBridge.extract_ub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroBridge.extract_ub

/-- info: 'TDLean.Spectral.FirstZeroBridge.xir_pos_of_chk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroBridge.xir_pos_of_chk

/-- info: 'TDLean.Spectral.FirstZeroBridge.Imsum_of_steps' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroBridge.Imsum_of_steps

/-- info: 'TDLean.Spectral.FirstZeroChk10.chk10' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk10.chk10

/-- info: 'TDLean.Spectral.FirstZeroChk10.msum10_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk10.msum10_le

/-- info: 'TDLean.Spectral.FirstZeroChk10.xir_10_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk10.xir_10_pos

/-- info: 'TDLean.Spectral.FirstZeroChk10.xir_zero_10_15' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk10.xir_zero_10_15

/-- info: 'TDLean.Spectral.FirstZeroChk16.xir_16_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.xir_16_neg

/-- info: 'TDLean.Spectral.FirstZeroChk16.M4fin_16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.M4fin_16

/-- info: 'TDLean.Spectral.FirstZeroChk16.xi_ne_zero_16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.xi_ne_zero_16

/-- info: 'TDLean.Spectral.FirstZeroChk16.xir_zero_14_16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.xir_zero_14_16

/-- info: 'TDLean.Spectral.JensenCountDisk.jensen_count_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountDisk.jensen_count_D

/-- info: 'TDLean.Spectral.JensenCountDisk.jensen_count_circleAverage_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenCountDisk.jensen_count_circleAverage_disk

/-- info: 'TDLean.Spectral.RatioLimit.ratio_cv1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RatioLimit.ratio_cv1

/-- info: 'TDLean.Spectral.RatioLimit.ratio_cv1_coq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RatioLimit.ratio_cv1_coq

/-- info: 'TDLean.Spectral.RatioLimit.ratio_sub_one_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RatioLimit.ratio_sub_one_bounds

/-- info: 'TDLean.Spectral.RatioLimit.ratio_tendsto_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RatioLimit.ratio_tendsto_real

/-- info: 'TDLean.Spectral.SecondZeroChk22.g_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroChk22.g_sound

/-- info: 'TDLean.Spectral.SecondZeroChk22.ssum22_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroChk22.ssum22_le

/-- info: 'TDLean.Spectral.SecondZeroChk22.chk22_meaning' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroChk22.chk22_meaning

/-- info: 'TDLean.Spectral.SecondZeroChk22.xir_22_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroChk22.xir_22_pos

/-- info: 'TDLean.Spectral.SecondZeroChk22.zetaCont_zero_15_22' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroChk22.zetaCont_zero_15_22

/-- info: 'TDLean.Spectral.ThirdZeroChk26.ssum26_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroChk26.ssum26_ge

/-- info: 'TDLean.Spectral.ThirdZeroChk26.xir_26_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroChk26.xir_26_neg

/-- info: 'TDLean.Spectral.ThirdZeroChk26.three_zeros_critical_line' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroChk26.three_zeros_critical_line

/-- info: 'TDLean.Spectral.ThirdZeroChk26.three_le_encard_zeros' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroChk26.three_le_encard_zeros

/-- info: 'TDLean.Spectral.WeylWinding.Wxi_never_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylWinding.Wxi_never_one

/-- info: 'TDLean.Spectral.WeylWinding.weyl_halfwinding_up' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylWinding.weyl_halfwinding_up

/-- info: 'TDLean.Spectral.WeylWinding.weyl_winding_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylWinding.weyl_winding_count

/-- info: 'TDLean.Spectral.WeylWinding.Wxi_phase' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylWinding.Wxi_phase

/-- info: 'TDLean.Spectral.WeylWinding.Wxi_antipode_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylWinding.Wxi_antipode_count

