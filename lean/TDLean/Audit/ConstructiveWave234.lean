/-
  TDLean.Audit.ConstructiveWave234 -- axiom guards for: Constructive ladder --
  averaging over heights

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxAvgReal

/-- info: 'TDLean.Constructive.Cx.qround_far2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qround_far2

/-- info: 'TDLean.Constructive.Cx.clip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clip

/-- info: 'TDLean.Constructive.Cx.clip_closer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clip_closer

/-- info: 'TDLean.Constructive.Cx.fd_clip_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_clip_le

/-- info: 'TDLean.Constructive.Cx.fd_clip_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_clip_gap

/-- info: 'TDLean.Constructive.Cx.mq_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_le_of

/-- info: 'TDLean.Constructive.Cx.root_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_dist

/-- info: 'TDLean.Constructive.Cx.rprod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rprod

/-- info: 'TDLean.Constructive.Cx.rprod_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rprod_nonneg

/-- info: 'TDLean.Constructive.Cx.prod_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_dist

/-- info: 'TDLean.Constructive.Cx.pow_ge_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ge_sq

/-- info: 'TDLean.Constructive.Cx.pow_ge_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ge_lin

/-- info: 'TDLean.Constructive.Cx.growth_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.growth_ok

/-- info: 'TDLean.Constructive.Cx.cprod_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cprod_le

/-- info: 'TDLean.Constructive.Cx.cprod_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cprod_pos

/-- info: 'TDLean.Constructive.Cx.mq_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_pow

/-- info: 'TDLean.Constructive.Cx.mq_cast_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_cast_le

/-- info: 'TDLean.Constructive.Cx.mq_pos_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_pos_num

/-- info: 'TDLean.Constructive.Cx.height_avg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.height_avg
