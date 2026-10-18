/-
  TDLean.Audit.ConstructiveWave81 -- axiom guards for: Constructive ladder --
  the geometric expansion integrated: `∮ F/(w − z) = 2πi Σ aₙ uⁿ + O(2^{−N})`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTaylor

/-! ### Constructive ladder -- finite sums of integrands; `e(κt)` Lipschitz; the expansion bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uc_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_esum

/-- info: 'TDLean.Constructive.Cx.int01_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_esum

/-- info: 'TDLean.Constructive.Cx.esum_mul_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_mul_dist

/-- info: 'TDLean.Constructive.Cx.lip_eeS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_eeS

/-- info: 'TDLean.Constructive.Cx.qpw_mq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_mq

/-- info: 'TDLean.Constructive.Cx.norm_ofQ_qpw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofQ_qpw

/-- info: 'TDLean.Constructive.Cx.qpw_half_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_half_le

/-- info: 'TDLean.Constructive.Cx.gt_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gt_pt

/-- info: 'TDLean.Constructive.Cx.rm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_le

/-- info: 'TDLean.Constructive.Cx.norm_pow_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_pow_le_one

/-- info: 'TDLean.Constructive.Cx.bTT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bTT

/-- info: 'TDLean.Constructive.Cx.expand_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expand_bound
