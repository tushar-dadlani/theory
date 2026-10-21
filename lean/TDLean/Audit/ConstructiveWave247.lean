/-
  TDLean.Audit.ConstructiveWave247 -- axiom guards for: Constructive ladder --
  N(T) unconditionally

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNTUncond

/-- info: 'TDLean.Constructive.Cx.ntm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntm

/-- info: 'TDLean.Constructive.Cx.ntK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntK

/-- info: 'TDLean.Constructive.Cx.nyT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nyT

/-- info: 'TDLean.Constructive.Cx.tp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_eqv

/-- info: 'TDLean.Constructive.Cx.ntp_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntp_ge

/-- info: 'TDLean.Constructive.Cx.ntp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntp_le

/-- info: 'TDLean.Constructive.Cx.ntm_Z0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntm_Z0

/-- info: 'TDLean.Constructive.Cx.ntm_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntm_sig

/-- info: 'TDLean.Constructive.Cx.h_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h_lo

/-- info: 'TDLean.Constructive.Cx.h_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h_hi

/-- info: 'TDLean.Constructive.Cx.half_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_ge

/-- info: 'TDLean.Constructive.Cx.half_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_le

/-- info: 'TDLean.Constructive.Cx.twice_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twice_half

/-- info: 'TDLean.Constructive.Cx.x1_lt_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.x1_lt_q

/-- info: 'TDLean.Constructive.Cx.q_lt_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_lt_x2

/-- info: 'TDLean.Constructive.Cx.x1_lt_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.x1_lt_x2

/-- info: 'TDLean.Constructive.Cx.x12_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.x12_eqv

/-- info: 'TDLean.Constructive.Cx.x2_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.x2_half

/-- info: 'TDLean.Constructive.Cx.abs_x1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_x1

/-- info: 'TDLean.Constructive.Cx.abs_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_x2

/-- info: 'TDLean.Constructive.Cx.abs_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_q

/-- info: 'TDLean.Constructive.Cx.xc_ha' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_ha

/-- info: 'TDLean.Constructive.Cx.neg_neg_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_neg_q

/-- info: 'TDLean.Constructive.Cx.neg_sum_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_sum_q

/-- info: 'TDLean.Constructive.Cx.negsum_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negsum_q

/-- info: 'TDLean.Constructive.Cx.y_sum0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y_sum0

/-- info: 'TDLean.Constructive.Cx.abs_pos_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_pos_le

/-- info: 'TDLean.Constructive.Cx.abs_neg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_neg_le

/-- info: 'TDLean.Constructive.Cx.abs_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_ge

/-- info: 'TDLean.Constructive.Cx.abs_neg_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_neg_ge

/-- info: 'TDLean.Constructive.Cx.line_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_conj

/-- info: 'TDLean.Constructive.Cx.ntK_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntK_ge

/-- info: 'TDLean.Constructive.Cx.ntK_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntK_m

/-- info: 'TDLean.Constructive.Cx.ntK_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntK_one

/-- info: 'TDLean.Constructive.Cx.ntK_mST' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ntK_mST

/-- info: 'TDLean.Constructive.Cx.N_T_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_T_uncond
