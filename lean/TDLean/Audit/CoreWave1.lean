/-
  TDLean.Audit.CoreWave1 -- axiom guards for: Constructive arithmetic core -- ArithmeticCore and its mathlib bridge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.ArithmeticCore
import TDLean.Core.Bridge

/-! ### Constructive arithmetic core -- ArithmeticCore and its mathlib bridge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.ArithmeticCore.Matching.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.Matching.trans

/-- info: 'TDLean.Core.ArithmeticCore.Collection.sample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.Collection.sample

/-- info: 'TDLean.Core.ArithmeticCore.gridSwap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.gridSwap

/-- info: 'TDLean.Core.ArithmeticCore.gridAssociate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.gridAssociate

/-- info: 'TDLean.Core.ArithmeticCore.joinSwap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.joinSwap

/-- info: 'TDLean.Core.ArithmeticCore.removeJoinedLeft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.removeJoinedLeft

/-- info: 'TDLean.Core.ArithmeticCore.Removal.multiplyRight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.Removal.multiplyRight

/-- info: 'TDLean.Core.ArithmeticCore.thirteenSplit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.thirteenSplit

/-- info: 'TDLean.Core.ArithmeticCore.thirteenMinusThree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.thirteenMinusThree

/-- info: 'TDLean.Core.ArithmeticCore.remainder_is_two_by_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.remainder_is_two_by_five

/-- info: 'TDLean.Core.ArithmeticCore.remainder_has_ten_points' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.remainder_has_ten_points

/-- info: 'TDLean.Core.ArithmeticCore.doubledRemoval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.doubledRemoval

/-- info: 'TDLean.Core.ArithmeticCore.doubled_remainder_has_twenty_points' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.ArithmeticCore.doubled_remainder_has_twenty_points

/-- info: 'TDLean.Core.Bridge.matchingEquiv' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.matchingEquiv

/-- info: 'TDLean.Core.Bridge.card_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.card_point

/-- info: 'TDLean.Core.Bridge.count_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.count_pos

/-- info: 'TDLean.Core.Bridge.count_eq_of_matching' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.count_eq_of_matching

/-- info: 'TDLean.Core.Bridge.matching_nonempty_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.matching_nonempty_iff

/-- info: 'TDLean.Core.Bridge.removal_count_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.removal_count_eq

/-- info: 'TDLean.Core.Bridge.remainder_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.remainder_unique

/-- info: 'TDLean.Core.Bridge.removal_nonempty_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.removal_nonempty_iff

/-- info: 'TDLean.Core.Bridge.hasGridShape_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.hasGridShape_iff

/-- info: 'TDLean.Core.Bridge.prime_iff_no_grid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.prime_iff_no_grid

/-- info: 'TDLean.Core.Bridge.sym1Matching' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.sym1Matching

/-- info: 'TDLean.Core.Bridge.sym2Matching' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.sym2Matching

/-- info: 'TDLean.Core.Bridge.sym3Matching' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.sym3Matching

/-- info: 'TDLean.Core.Bridge.crt6_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.crt6_dec

/-- info: 'TDLean.Core.Bridge.crt6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.crt6

/-- info: 'TDLean.Core.Bridge.cubeSplit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.cubeSplit

/-- info: 'TDLean.Core.Bridge.fanoRemoval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.fanoRemoval

/-- info: 'TDLean.Core.Bridge.fano_remainder_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.fano_remainder_count

/-- info: 'TDLean.Core.Bridge.fanoRemoval_removes_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Bridge.fanoRemoval_removes_zero

