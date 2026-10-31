/-
  TDLean.Audit.ConstructiveWave625 -- axiom guards for: the weighted right side of the rectangle is O(2^-n) (W625).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRgtWeight

/-! ### the weighted right side of the rectangle is O(2^-n) (W625)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.im_sub_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sub_le_norm

/-- info: 'TDLean.Constructive.Cx.mul_cI_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_cI_alg

/-- info: 'TDLean.Constructive.Cx.R.integral_sub_congr_on' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_sub_congr_on

/-- info: 'TDLean.Constructive.Cx.eqv_zero_of_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_zero_of_abs_le

/-- info: 'TDLean.Constructive.Cx.R.integral_degen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_degen

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_of_int_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_of_int_lt

/-- info: 'TDLean.Constructive.Cx.vpR_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vpR_FD

/-- info: 'TDLean.Constructive.Cx.vpR_zLD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vpR_zLD

/-- info: 'TDLean.Constructive.Cx.rgtPsi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgtPsi_bd

/-- info: 'TDLean.Constructive.Cx.rgtPsi_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgtPsi_uc

/-- info: 'TDLean.Constructive.Cx.rgtH_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgtH_uc

/-- info: 'TDLean.Constructive.Cx.rgtH_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgtH_bd

/-- info: 'TDLean.Constructive.Cx.rgt_int_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_int_sub

/-- info: 'TDLean.Constructive.Cx.rgt_weighted_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_weighted_bd

