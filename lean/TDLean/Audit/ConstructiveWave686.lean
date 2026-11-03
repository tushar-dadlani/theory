/-
  TDLean.Audit.ConstructiveWave686 -- axiom guards for: the far part of a horizontal side with a decaying bound,
  `179/10 + (x₂ − 8)/8000` instead of `7(2x₂ − 17/10)` (W686).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringDec

/-! ### `Cx.R.integral_abs_le_on`, `Cx.logAbsU_near`, `Cx.zfar_near`, `Cx.side_zfar_dec`, `Cx.turing_certify_dec0` (W686)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.total_eqvC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.total_eqvC

/-- info: 'TDLean.Constructive.Cx.R.integral_abs_le_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_abs_le_on

/-- info: 'TDLean.Constructive.Cx.norm_one_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_one_R

/-- info: 'TDLean.Constructive.Cx.logAbsU_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logAbsU_near

/-- info: 'TDLean.Constructive.Cx.zNc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNc_le

/-- info: 'TDLean.Constructive.Cx.zfar_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfar_near

/-- info: 'TDLean.Constructive.Cx.far_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_piece

/-- info: 'TDLean.Constructive.Cx.abs_mq_leX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_mq_leX

/-- info: 'TDLean.Constructive.Cx.two_mul_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_mul_le

/-- info: 'TDLean.Constructive.Cx.mq_lt_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_lt_mq

/-- info: 'TDLean.Constructive.Cx.side_zfar_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zfar_dec

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec0
