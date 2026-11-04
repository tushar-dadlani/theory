/-
  TDLean.Audit.ConstructiveWave701 -- axiom guards for: Selberg phase H1, the explicit sums (W701).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelSums

/-! ### W701

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sumR_le_constR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumR_le_constR

/-- info: 'TDLean.Constructive.Cx.sum2_le_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum2_le_const

/-- info: 'TDLean.Constructive.Cx.sum4_le_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum4_le_const

/-- info: 'TDLean.Constructive.Cx.cMol_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cMol_sum_le

/-- info: 'TDLean.Constructive.Cx.quarter_neg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_neg_le

/-- info: 'TDLean.Constructive.Cx.wQ_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQ_abs_le

/-- info: 'TDLean.Constructive.Cx.wQ_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQ_sum_le

/-- info: 'TDLean.Constructive.Cx.wQ_esum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQ_esum_le

/-- info: 'TDLean.Constructive.Cx.xH_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xH_sum_le

/-- info: 'TDLean.Constructive.Cx.yH_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yH_sum_le

/-- info: 'TDLean.Constructive.Cx.rmul_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rmul_one

/-- info: 'TDLean.Constructive.Cx.rmul_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rmul_zero
