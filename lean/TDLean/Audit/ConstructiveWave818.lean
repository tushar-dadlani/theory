/-
  TDLean.Audit.ConstructiveWave818 -- axiom guards for: closed form and decay of the test weight: z²f̂(z) + e^{iz} + e^{−iz} = 2 and ‖h(x+iy)‖(1+x²)² ≤ C²e^{2|y|} (tfS_closed, tfH_decay); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTestDecay

/-! ### W818

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tfadd4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfadd4_alg

/-- info: 'TDLean.Constructive.Cx.tfadd_mul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfadd_mul_alg

/-- info: 'TDLean.Constructive.Cx.tdPsumN_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdPsumN_add

/-- info: 'TDLean.Constructive.Cx.expC_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expC_add

/-- info: 'TDLean.Constructive.Cx.psum_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_add

/-- info: 'TDLean.Constructive.Cx.tfpow_mul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfpow_mul_alg

/-- info: 'TDLean.Constructive.Cx.tfpow_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfpow_cmul

/-- info: 'TDLean.Constructive.Cx.pow_norm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_norm_one

/-- info: 'TDLean.Constructive.Cx.expC_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expC_scale

/-- info: 'TDLean.Constructive.Cx.tfscale_term_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfscale_term_alg

/-- info: 'TDLean.Constructive.Cx.tdPsumN_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdPsumN_scale

/-- info: 'TDLean.Constructive.Cx.psum_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_scale

/-- info: 'TDLean.Constructive.Cx.tfsh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfsh2

/-- info: 'TDLean.Constructive.Cx.sh2_base_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh2_base_alg

/-- info: 'TDLean.Constructive.Cx.sh2_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh2_step_alg

/-- info: 'TDLean.Constructive.Cx.psumN_sh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_sh2

/-- info: 'TDLean.Constructive.Cx.shift2_err_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift2_err_alg

/-- info: 'TDLean.Constructive.Cx.psum_shift2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_shift2

/-- info: 'TDLean.Constructive.Cx.tfc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfc2

/-- info: 'TDLean.Constructive.Cx.c2_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2_exp

/-- info: 'TDLean.Constructive.Cx.psumN_c2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_c2

/-- info: 'TDLean.Constructive.Cx.psum_c2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_c2

/-- info: 'TDLean.Constructive.Cx.tfa_le2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfa_le2

/-- info: 'TDLean.Constructive.Cx.sh2_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh2_exp

/-- info: 'TDLean.Constructive.Cx.tfeP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfeP

/-- info: 'TDLean.Constructive.Cx.tfeM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfeM

/-- info: 'TDLean.Constructive.Cx.norm_cI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cI

/-- info: 'TDLean.Constructive.Cx.norm_mcI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mcI

/-- info: 'TDLean.Constructive.Cx.tftcoef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tftcoef

/-- info: 'TDLean.Constructive.Cx.ecoef_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ecoef_two

/-- info: 'TDLean.Constructive.Cx.tfc_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfc_two

/-- info: 'TDLean.Constructive.Cx.tf_tstep_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_tstep_alg

/-- info: 'TDLean.Constructive.Cx.tcoef_succ2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_succ2

/-- info: 'TDLean.Constructive.Cx.tcoef_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_zero_alg

/-- info: 'TDLean.Constructive.Cx.tf_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_coef

/-- info: 'TDLean.Constructive.Cx.expS_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expS_scale

/-- info: 'TDLean.Constructive.Cx.tfS_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_closed

/-- info: 'TDLean.Constructive.Cx.re_cIz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_cIz

/-- info: 'TDLean.Constructive.Cx.re_mcIz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_mcIz

/-- info: 'TDLean.Constructive.Cx.exp_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_le_abs

/-- info: 'TDLean.Constructive.Cx.tfclosed_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfclosed_alg

/-- info: 'TDLean.Constructive.Cx.tfS_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_big

/-- info: 'TDLean.Constructive.Cx.tfS_big2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_big2

/-- info: 'TDLean.Constructive.Cx.tfC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfC

/-- info: 'TDLean.Constructive.Cx.tfS_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_decay

/-- info: 'TDLean.Constructive.Cx.tfH_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH_decay
