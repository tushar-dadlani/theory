/-
  TDLean.Audit.ConstructiveWave188 -- axiom guards for: Constructive ladder --
  Backlund's argument bound: one piece, and the pieces summed

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBacklund

/-- info: 'TDLean.Constructive.Cx.bk1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bk1

/-- info: 'TDLean.Constructive.Cx.bk2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bk2

/-- info: 'TDLean.Constructive.Cx.bk3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bk3

/-- info: 'TDLean.Constructive.Cx.uci_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_mul

/-- info: 'TDLean.Constructive.Cx.uci_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_inv

/-- info: 'TDLean.Constructive.Cx.sideU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideU

/-- info: 'TDLean.Constructive.Cx.neg_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_abs_le

/-- info: 'TDLean.Constructive.Cx.ld_of_near_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_of_near_one

/-- info: 'TDLean.Constructive.Cx.piece_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_arg

/-- info: 'TDLean.Constructive.Cx.bsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bsum

/-- info: 'TDLean.Constructive.Cx.im_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sum

/-- info: 'TDLean.Constructive.Cx.piece_global' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_global
