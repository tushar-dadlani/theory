/-
  TDLean.Audit.ConstructiveWave171 -- axiom guards for: Constructive ladder --
  the estimates of the FTA iteration

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFTA

/-- info: 'TDLean.Constructive.R.le_of_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_pw_le

/-- info: 'TDLean.Constructive.Cx.fx_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fx_le

/-- info: 'TDLean.Constructive.Cx.fx2_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fx2_nonneg

/-- info: 'TDLean.Constructive.Cx.fq_le_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq_le_fr

/-- info: 'TDLean.Constructive.Cx.fr_le_fs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fr_le_fs2

/-- info: 'TDLean.Constructive.Cx.qposB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qposB

/-- info: 'TDLean.Constructive.Cx.fs_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fs_pos

/-- info: 'TDLean.Constructive.Cx.fr_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fr_pos

/-- info: 'TDLean.Constructive.Cx.fq_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq_nonneg

/-- info: 'TDLean.Constructive.Cx.norm_sq_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_sq_le_two

/-- info: 'TDLean.Constructive.Cx.ofQ_qpw_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_qpw_pos

/-- info: 'TDLean.Constructive.Cx.M_le_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.M_le_pw

/-- info: 'TDLean.Constructive.Cx.pw_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_swap

/-- info: 'TDLean.Constructive.Cx.sb_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sb_normSq

/-- info: 'TDLean.Constructive.Cx.twoM_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twoM_le

/-- info: 'TDLean.Constructive.Cx.step_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.step_bound

/-- info: 'TDLean.Constructive.Cx.gsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum

/-- info: 'TDLean.Constructive.Cx.gsum_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum_nonneg

/-- info: 'TDLean.Constructive.Cx.gsum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum_eq

/-- info: 'TDLean.Constructive.Cx.gsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum_le

/-- info: 'TDLean.Constructive.Cx.pw_mul_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_mul_lin_le
