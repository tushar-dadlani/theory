/-
  TDLean.Audit.ConstructiveWave225 -- axiom guards for: Constructive ladder --
  a monic polynomial bounded below off its near roots

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyLowAsm

/-- info: 'TDLean.Constructive.Cx.pw_ofQc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_ofQc

/-- info: 'TDLean.Constructive.Cx.qpw_posN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_posN

/-- info: 'TDLean.Constructive.Cx.R.le_of_sq_le_ge1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_sq_le_ge1

/-- info: 'TDLean.Constructive.Cx.normSq_ge_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ge_half

/-- info: 'TDLean.Constructive.Cx.ofQ_sub_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_sub_sq

/-- info: 'TDLean.Constructive.Cx.ns_far_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_far_split

/-- info: 'TDLean.Constructive.Cx.qle_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qle_of_pos

/-- info: 'TDLean.Constructive.Cx.poly_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_low
