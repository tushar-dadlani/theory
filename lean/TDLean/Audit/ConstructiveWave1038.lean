/-
  TDLean.Audit.ConstructiveWave1038 -- axiom guards for: convolution of coefficient sequences, associativity (conv_assoc); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiConv

/-! ### W1038

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liSum_congrE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_congrE

/-- info: 'TDLean.Constructive.Cx.liSum_addE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_addE

/-- info: 'TDLean.Constructive.Cx.liSum_negE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_negE

/-- info: 'TDLean.Constructive.Cx.liSum_mulE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_mulE

/-- info: 'TDLean.Constructive.Cx.liSum_mulR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_mulR

/-- info: 'TDLean.Constructive.Cx.qSum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSum

/-- info: 'TDLean.Constructive.Cx.qSum_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSum_ofQ

/-- info: 'TDLean.Constructive.Cx.liSum_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_abs_le

/-- info: 'TDLean.Constructive.Cx.liSum_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_first

/-- info: 'TDLean.Constructive.Cx.conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv

/-- info: 'TDLean.Constructive.Cx.li_tri_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_tri_swap

/-- info: 'TDLean.Constructive.Cx.conv_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_assoc

/-- info: 'TDLean.Constructive.Cx.conv_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_congr

/-- info: 'TDLean.Constructive.Cx.conv_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_last
