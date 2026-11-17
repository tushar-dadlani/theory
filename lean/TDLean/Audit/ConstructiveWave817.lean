/-
  TDLean.Audit.ConstructiveWave817 -- axiom guards for: a test weight for the Weil route: h = |f̂|² for the hat f, entire, real and nonnegative on ℝ, as a weight for windh_exact_xi (tfH, tfH_nonneg, windh_tfW); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTestFn

/-! ### W817

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_h_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_h_le

/-- info: 'TDLean.Constructive.Cx.psumEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumEnt

/-- info: 'TDLean.Constructive.Cx.Ent.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.mul

/-- info: 'TDLean.Constructive.Cx.aff_der_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aff_der_alg

/-- info: 'TDLean.Constructive.Cx.tf_ball_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tf_ball_respects

/-- info: 'TDLean.Constructive.Cx.Ent.affine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.affine

/-- info: 'TDLean.Constructive.Cx.tfa' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfa

/-- info: 'TDLean.Constructive.Cx.tm_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_two

/-- info: 'TDLean.Constructive.Cx.tfa_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfa_le

/-- info: 'TDLean.Constructive.Cx.tfc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfc

/-- info: 'TDLean.Constructive.Cx.tfa_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfa_exp

/-- info: 'TDLean.Constructive.Cx.tfS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS

/-- info: 'TDLean.Constructive.Cx.tfS'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS'

/-- info: 'TDLean.Constructive.Cx.tfEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfEnt

/-- info: 'TDLean.Constructive.Cx.tfH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH

/-- info: 'TDLean.Constructive.Cx.tfH'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH'

/-- info: 'TDLean.Constructive.Cx.tfHEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfHEnt

/-- info: 'TDLean.Constructive.Cx.IsReal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IsReal

/-- info: 'TDLean.Constructive.Cx.isReal_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isReal_mul

/-- info: 'TDLean.Constructive.Cx.isReal_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isReal_add

/-- info: 'TDLean.Constructive.Cx.pow_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_real

/-- info: 'TDLean.Constructive.Cx.psumN_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_real

/-- info: 'TDLean.Constructive.Cx.tfS_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_real

/-- info: 'TDLean.Constructive.Cx.tfH_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH_real

/-- info: 'TDLean.Constructive.Cx.tfH_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH_nonneg

/-- info: 'TDLean.Constructive.Cx.tfS_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_zero

/-- info: 'TDLean.Constructive.Cx.tfH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfH_zero

/-- info: 'TDLean.Constructive.Cx.wC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wC

/-- info: 'TDLean.Constructive.Cx.wD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD

/-- info: 'TDLean.Constructive.Cx.norm_wC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wC

/-- info: 'TDLean.Constructive.Cx.norm_wD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wD

/-- info: 'TDLean.Constructive.Cx.gam_of_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_of_w

/-- info: 'TDLean.Constructive.Cx.tfW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW

/-- info: 'TDLean.Constructive.Cx.tfW'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW'

/-- info: 'TDLean.Constructive.Cx.tfWEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfWEnt

/-- info: 'TDLean.Constructive.Cx.tfW_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_line

/-- info: 'TDLean.Constructive.Cx.tfW_line_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_line_nonneg

/-- info: 'TDLean.Constructive.Cx.windh_tfW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_tfW
