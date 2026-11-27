/-
  TDLean.Audit.TypeSysWave3 -- axiom guards for: TypeSys W3a: numbers, counting and order from the types of System F.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Numerals

/-! ### TypeSys W3a: numbers, counting and order from the types of System F

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.par_nf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.par_nf

/-- info: 'TDLean.TypeSys.star_nf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.star_nf

/-- info: 'TDLean.TypeSys.conv_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_nf

/-- info: 'TDLean.TypeSys.num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_inj

/-- info: 'TDLean.TypeSys.num_typed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_typed

/-- info: 'TDLean.TypeSys.natT_type' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.natT_type

/-- info: 'TDLean.TypeSys.num_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_app

/-- info: 'TDLean.TypeSys.succ_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.succ_check

/-- info: 'TDLean.TypeSys.add_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.add_check

/-- info: 'TDLean.TypeSys.mul_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.mul_check

/-- info: 'TDLean.TypeSys.succ_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.succ_conv

/-- info: 'TDLean.TypeSys.add_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.add_conv

/-- info: 'TDLean.TypeSys.mul_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.mul_conv

/-- info: 'TDLean.TypeSys.iszero_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.iszero_check

/-- info: 'TDLean.TypeSys.tt_ne_ff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.tt_ne_ff

/-- info: 'TDLean.TypeSys.iszero_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.iszero_conv

/-- info: 'TDLean.TypeSys.pred_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.pred_check

/-- info: 'TDLean.TypeSys.sub_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sub_check

/-- info: 'TDLean.TypeSys.leq_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.leq_check

/-- info: 'TDLean.TypeSys.pred_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.pred_conv

/-- info: 'TDLean.TypeSys.sub_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sub_conv

/-- info: 'TDLean.TypeSys.leq_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.leq_conv

/-- info: 'TDLean.TypeSys.leq_decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.leq_decides

/-- info: 'TDLean.TypeSys.add_decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.add_decides

