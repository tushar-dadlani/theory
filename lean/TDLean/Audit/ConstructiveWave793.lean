/-
  TDLean.Audit.ConstructiveWave793 -- axiom guards for: the monotonicity form implies the Riemann hypothesis (W793), one direction of a reformulation:
  `Cx.XiMono` (Sondow–Dumitrescu 2010: `|ξ(w − γ)| ≤ |ξ(w)|` for every rational `γ > 0` and `Re w ≥ 1/4 + γ/2`,
  `w = s/2`) is stated; under it `ξ` has no exact zero right of the line (`Cx.mono_zero_left`, `Cx.mono_seg`,
  `Cx.xi_ident` by the identity theorem on a disc, `Cx.mono_chain`, `Cx.xi_nz_right`, `Cx.mono_xi_nozero`); an
  exact zero of `(s−1)ζ(s)` is apart from `1` and is a zero of `ξ` (`Cx.zeta1_zero_apart`,
  `Cx.xi_zero_of_zeta1`), hence `Cx.mono_zeta1_nozero` and, with W792, `Cx.mono_rh : XiMono → RiemannHypothesis`.
  Neither statement is proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoDef
import TDLean.Constructive.CxMonoConvIdent
import TDLean.Constructive.CxMonoConv

/-! ### W793

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiMono

/-- info: 'TDLean.Constructive.Cx.dNeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dNeg

/-- info: 'TDLean.Constructive.Cx.norm_dNeg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dNeg_mul

/-- info: 'TDLean.Constructive.Cx.norm_dNeg_pow_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dNeg_pow_mul

/-- info: 'TDLean.Constructive.Cx.dir_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dir_neg

/-- info: 'TDLean.Constructive.Cx.norm_dNeg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dNeg_le

/-- info: 'TDLean.Constructive.Cx.seg_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_neg

/-- info: 'TDLean.Constructive.Cx.mono_zero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_zero_left

/-- info: 'TDLean.Constructive.Cx.mnG_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnG_le

/-- info: 'TDLean.Constructive.Cx.mono_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_seg

/-- info: 'TDLean.Constructive.Cx.mcRho4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcRho4_le

/-- info: 'TDLean.Constructive.Cx.db_ball4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_ball4

/-- info: 'TDLean.Constructive.Cx.xi_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_ident

/-- info: 'TDLean.Constructive.Cx.mnC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnC

/-- info: 'TDLean.Constructive.Cx.mnC_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnC_ball

/-- info: 'TDLean.Constructive.Cx.mnR_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnR_nonneg

/-- info: 'TDLean.Constructive.Cx.mnR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnR_le

/-- info: 'TDLean.Constructive.Cx.mnC_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnC_shift

/-- info: 'TDLean.Constructive.Cx.mnC_shift_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnC_shift_norm

/-- info: 'TDLean.Constructive.Cx.mnC_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mnC_zero

/-- info: 'TDLean.Constructive.Cx.mono_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_chain

/-- info: 'TDLean.Constructive.Cx.xi_nz_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_nz_right

/-- info: 'TDLean.Constructive.Cx.mono_xi_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_xi_nozero

/-- info: 'TDLean.Constructive.Cx.mcv_qC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_qC

/-- info: 'TDLean.Constructive.Cx.mcv_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_inv

/-- info: 'TDLean.Constructive.Cx.mcv_one_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_one_alg

/-- info: 'TDLean.Constructive.Cx.zeta1_zero_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_zero_apart

/-- info: 'TDLean.Constructive.Cx.mcv_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_re

/-- info: 'TDLean.Constructive.Cx.mcv_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_dbl

/-- info: 'TDLean.Constructive.Cx.mcv_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_sub

/-- info: 'TDLean.Constructive.Cx.mcv_re_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_re_low

/-- info: 'TDLean.Constructive.Cx.mcv_half_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcv_half_apart

/-- info: 'TDLean.Constructive.Cx.xi_zero_of_zeta1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_zero_of_zeta1

/-- info: 'TDLean.Constructive.Cx.mono_zeta1_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_zeta1_nozero

/-- info: 'TDLean.Constructive.Cx.mono_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_rh
