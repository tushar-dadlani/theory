/-
  TDLean.Audit.ConstructiveWave411 -- axiom guards for: W411: the start of the three-circles chain for (s-1)zeta(s).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeStart

/-! ### W411: the start of the three-circles chain for (s-1)zeta(s)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.TChain.q_nsq_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.q_nsq_pos

/-- info: 'TDLean.Constructive.Cx.TChain.nsq_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.nsq_pos

/-- info: 'TDLean.Constructive.Cx.TChain.re0_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.re0_le

/-- info: 'TDLean.Constructive.Cx.zeta1_mul_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_mul_eq

/-- info: 'TDLean.Constructive.Cx.nsq_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_add_le

/-- info: 'TDLean.Constructive.Cx.nsq_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_nonneg

/-- info: 'TDLean.Constructive.Cx.sub_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_split

/-- info: 'TDLean.Constructive.Cx.nsq_c_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_c_one

/-- info: 'TDLean.Constructive.Cx.start_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_ratio

