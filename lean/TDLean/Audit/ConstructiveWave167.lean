/-
  TDLean.Audit.ConstructiveWave167 -- axiom guards for: Constructive ladder --
  Kneser's descent step

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKnDesc

/-- info: 'TDLean.Constructive.R.pw_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_exp

/-- info: 'TDLean.Constructive.R.exp_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_pw_le

/-- info: 'TDLean.Constructive.Cx.normSq_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_exp

/-- info: 'TDLean.Constructive.Cx.ns_exp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_exp_le

/-- info: 'TDLean.Constructive.Cx.ns_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_split

/-- info: 'TDLean.Constructive.Cx.ns_add2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_add2

/-- info: 'TDLean.Constructive.Cx.ns_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_dsum

/-- info: 'TDLean.Constructive.Cx.le_mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_mul_inv

/-- info: 'TDLean.Constructive.Cx.mul_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_inv_le

/-- info: 'TDLean.Constructive.Cx.knα' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knα

/-- info: 'TDLean.Constructive.Cx.sqrt_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqrt_facts

/-- info: 'TDLean.Constructive.Cx.knα_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knα_spec

/-- info: 'TDLean.Constructive.Cx.R.cancel_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.cancel_mul

/-- info: 'TDLean.Constructive.Cx.normSq_le_norm_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_le_norm_sq

/-- info: 'TDLean.Constructive.Cx.norm_ge_of_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ge_of_normSq

/-- info: 'TDLean.Constructive.Cx.knT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knT

/-- info: 'TDLean.Constructive.Cx.bx_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bx_alg

/-- info: 'TDLean.Constructive.Cx.tb_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_alg

/-- info: 'TDLean.Constructive.Cx.knT_bk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knT_bk

/-- info: 'TDLean.Constructive.Cx.normSq_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_neg

/-- info: 'TDLean.Constructive.Cx.normSq_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ofR

/-- info: 'TDLean.Constructive.Cx.knT_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knT_normSq

/-- info: 'TDLean.Constructive.Cx.selT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selT

/-- info: 'TDLean.Constructive.Cx.mskT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mskT

/-- info: 'TDLean.Constructive.Cx.sel_msk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_msk

/-- info: 'TDLean.Constructive.Cx.dsum_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_sel

/-- info: 'TDLean.Constructive.Cx.dsum_split0k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_split0k

/-- info: 'TDLean.Constructive.Cx.R.sumR_constR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.sumR_constR

/-- info: 'TDLean.Constructive.Cx.msk_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.msk_sum_le

/-- info: 'TDLean.Constructive.Cx.cancel_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_le

/-- info: 'TDLean.Constructive.Cx.desc_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.desc_final

/-- info: 'TDLean.Constructive.Cx.kt_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kt_normSq

/-- info: 'TDLean.Constructive.Cx.kz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz

/-- info: 'TDLean.Constructive.Cx.kz_bk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz_bk

/-- info: 'TDLean.Constructive.Cx.kz_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz_le

/-- info: 'TDLean.Constructive.Cx.xe_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xe_alg

/-- info: 'TDLean.Constructive.Cx.normSq_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ofR_mul

/-- info: 'TDLean.Constructive.Cx.le_mul_invSucc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_mul_invSucc

/-- info: 'TDLean.Constructive.Cx.kn_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_rest

/-- info: 'TDLean.Constructive.Cx.kn_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_descent
