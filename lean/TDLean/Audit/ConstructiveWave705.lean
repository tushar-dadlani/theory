/-
  TDLean.Audit.ConstructiveWave705 -- axiom guards for: Selberg phase H2c, PK in closed form (W705).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelPK

/-! ### W705

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ebpB_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ebpB_nonneg

/-- info: 'TDLean.Constructive.Cx.EBP_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EBP_le

/-- info: 'TDLean.Constructive.Cx.blkR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blkR_le

/-- info: 'TDLean.Constructive.Cx.blk_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_alg

/-- info: 'TDLean.Constructive.Cx.blk_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_lin

/-- info: 'TDLean.Constructive.Cx.mq_dbl_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_dbl_sub

/-- info: 'TDLean.Constructive.Cx.mq_sub_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_sub_zero

/-- info: 'TDLean.Constructive.Cx.abs_eq_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_eq_mq

/-- info: 'TDLean.Constructive.Cx.dif_eq_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dif_eq_mq

/-- info: 'TDLean.Constructive.Cx.innE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.innE_le

/-- info: 'TDLean.Constructive.Cx.pKE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pKE_le
