/-
  TDLean.Audit.ConstructiveWave425 -- axiom guards for: W425: Lindeloef at rational heights.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLindRat

/-! ### W425: Lindeloef at rational heights

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.vroot8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vroot8

/-- info: 'TDLean.Constructive.Cx.v_pow8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.v_pow8

/-- info: 'TDLean.Constructive.Cx.c3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c3

/-- info: 'TDLean.Constructive.Cx.Az3_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Az3_bits

/-- info: 'TDLean.Constructive.Cx.lnat_Az' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_Az

/-- info: 'TDLean.Constructive.Cx.qδ14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qδ14

/-- info: 'TDLean.Constructive.Cx.qlam12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlam12

/-- info: 'TDLean.Constructive.Cx.qlam6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlam6

/-- info: 'TDLean.Constructive.Cx.lwidth_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwidth_le

/-- info: 'TDLean.Constructive.Cx.lheight_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lheight_le

/-- info: 'TDLean.Constructive.Cx.q_mqA_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_mqA_inv

/-- info: 'TDLean.Constructive.Cx.q_two_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_two_inv

/-- info: 'TDLean.Constructive.Cx.comb_lind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.comb_lind

/-- info: 'TDLean.Constructive.Cx.lind_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_rat

