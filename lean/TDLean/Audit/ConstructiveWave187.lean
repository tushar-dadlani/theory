/-
  TDLean.Audit.ConstructiveWave187 -- axiom guards for: Constructive ladder --
  the argument of a polynomial along a horizontal segment

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgPoly

/-- info: 'TDLean.Constructive.Cx.lowA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowA

/-- info: 'TDLean.Constructive.Cx.lowB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowB

/-- info: 'TDLean.Constructive.Cx.lt_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lt_shift

/-- info: 'TDLean.Constructive.Cx.eK16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eK16

/-- info: 'TDLean.Constructive.Cx.not_16_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.not_16_14

/-- info: 'TDLean.Constructive.Cx.norm_cI_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cI_neg

/-- info: 'TDLean.Constructive.Cx.norm_cI_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cI_one

/-- info: 'TDLean.Constructive.Cx.norm_one_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_one_neg

/-- info: 'TDLean.Constructive.Cx.root_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_rot

/-- info: 'TDLean.Constructive.Cx.hp_shift_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_shift_deriv

/-- info: 'TDLean.Constructive.Cx.hp_shift_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_shift_lip

/-- info: 'TDLean.Constructive.Cx.inv_path_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_path_lip

/-- info: 'TDLean.Constructive.Cx.root_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_arg

/-- info: 'TDLean.Constructive.Cx.isum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isum

/-- info: 'TDLean.Constructive.Cx.isum_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isum_uci

/-- info: 'TDLean.Constructive.Cx.isum_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isum_resp

/-- info: 'TDLean.Constructive.Cx.isum_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isum_arg

/-- info: 'TDLean.Constructive.Cx.wsum_isum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_isum

/-- info: 'TDLean.Constructive.Cx.poly_path_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_path_eq

/-- info: 'TDLean.Constructive.Cx.poly_path_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_path_uci

/-- info: 'TDLean.Constructive.Cx.poly_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_arg
