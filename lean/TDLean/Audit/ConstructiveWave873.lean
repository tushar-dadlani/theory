/-
  TDLean.Audit.ConstructiveWave873 -- axiom guards for: Weil s explicit formula, unconditional (zside_exists, weil_explicit); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilLandau

/-! ### W873

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hwL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hwL

/-- info: 'TDLean.Constructive.Cx.hbL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hbL

/-- info: 'TDLean.Constructive.Cx.ofQmulW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQmulW

/-- info: 'TDLean.Constructive.Cx.half_leW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_leW

/-- info: 'TDLean.Constructive.Cx.conj_quot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_quot

/-- info: 'TDLean.Constructive.Cx.boxL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxL

/-- info: 'TDLean.Constructive.Cx.pdomL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdomL

/-- info: 'TDLean.Constructive.Cx.normL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normL

/-- info: 'TDLean.Constructive.Cx.lineGT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineGT

/-- info: 'TDLean.Constructive.Cx.lineZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineZ

/-- info: 'TDLean.Constructive.Cx.conj_im_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_im_abs

/-- info: 'TDLean.Constructive.Cx.lineZc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineZc

/-- info: 'TDLean.Constructive.Cx.ysL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysL

/-- info: 'TDLean.Constructive.Cx.qq_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_lo

/-- info: 'TDLean.Constructive.Cx.qq_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_hi

/-- info: 'TDLean.Constructive.Cx.ylo_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ylo_L

/-- info: 'TDLean.Constructive.Cx.yhi_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yhi_L

/-- info: 'TDLean.Constructive.Cx.ysL_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysL_abs

/-- info: 'TDLean.Constructive.Cx.ysL_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysL_one

/-- info: 'TDLean.Constructive.Cx.pt_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_true

/-- info: 'TDLean.Constructive.Cx.pt_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_false

/-- info: 'TDLean.Constructive.Cx.re2_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re2_of

/-- info: 'TDLean.Constructive.Cx.zh7_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh7_of

/-- info: 'TDLean.Constructive.Cx.LamBw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamBw

/-- info: 'TDLean.Constructive.Cx.PCw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PCw

/-- info: 'TDLean.Constructive.Cx.psib_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psib_alg

/-- info: 'TDLean.Constructive.Cx.psib_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psib_le

/-- info: 'TDLean.Constructive.Cx.two_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_mq

/-- info: 'TDLean.Constructive.Cx.tbW_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tbW_alg

/-- info: 'TDLean.Constructive.Cx.topB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.topB_le

/-- info: 'TDLean.Constructive.Cx.kl_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kl_core

/-- info: 'TDLean.Constructive.Cx.tbn_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tbn_lin

/-- info: 'TDLean.Constructive.Cx.cZL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cZL

/-- info: 'TDLean.Constructive.Cx.zlowL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlowL

/-- info: 'TDLean.Constructive.Cx.zld_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zld_fin

/-- info: 'TDLean.Constructive.Cx.zldL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zldL

/-- info: 'TDLean.Constructive.Cx.zside_param' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zside_param

/-- info: 'TDLean.Constructive.Cx.zside_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zside_exists

/-- info: 'TDLean.Constructive.Cx.weil_explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_explicit
