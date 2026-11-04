/-
  TDLean.Audit.ConstructiveWave706 -- axiom guards for: Selberg phase H2d, exponentials as dyadic rationals (W706).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelErr

/-! ### W706

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q2i_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2i_succ

/-- info: 'TDLean.Constructive.Cx.exp_neg_nat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_nat_le

/-- info: 'TDLean.Constructive.Cx.exp_nat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_nat_le

/-- info: 'TDLean.Constructive.Cx.exp_quarter_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_quarter_le

/-- info: 'TDLean.Constructive.Cx.exp_neg_half_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_half_ge

/-- info: 'TDLean.Constructive.Cx.kap0_pow_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap0_pow_ge

/-- info: 'TDLean.Constructive.Cx.bline_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bline_le

/-- info: 'TDLean.Constructive.Cx.epsPair_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsPair_le

/-- info: 'TDLean.Constructive.Cx.epsPair_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsPair_nn

/-- info: 'TDLean.Constructive.Cx.ptE1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptE1_le

/-- info: 'TDLean.Constructive.Cx.ptE2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptE2_le
