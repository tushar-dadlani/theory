/-
  TDLean.Audit.CoreWave2 -- axiom guards for: Constructive arithmetic core -- division with remainder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.Division
import TDLean.Core.DivisionCore

/-! ### Constructive arithmetic core -- division with remainder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.DivisionCore.fiveSplit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.fiveSplit

/-- info: 'TDLean.Core.DivisionCore.threeUnderFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.threeUnderFive

/-- info: 'TDLean.Core.DivisionCore.thirteenDivFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.thirteenDivFive

/-- info: 'TDLean.Core.DivisionCore.thirteen_div_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.thirteen_div_five

/-- info: 'TDLean.Core.DivisionCore.threeDivFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.threeDivFive

/-- info: 'TDLean.Core.DivisionCore.three_div_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.three_div_five

/-- info: 'TDLean.Core.DivisionCore.tenDivFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.tenDivFive

/-- info: 'TDLean.Core.DivisionCore.ten_div_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.ten_div_five

/-- info: 'TDLean.Core.DivisionCore.Division.count_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.Division.count_eq

/-- info: 'TDLean.Core.DivisionCore.Division.spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.Division.spec

/-- info: 'TDLean.Core.DivisionCore.Division.unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.Division.unique

/-- info: 'TDLean.Core.DivisionCore.Division.shape_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivisionCore.Division.shape_eq

/-- info: 'TDLean.Core.Division.pointEquivFin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.pointEquivFin

/-- info: 'TDLean.Core.Division.matchOfCount' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.matchOfCount

/-- info: 'TDLean.Core.Division.removalOfLt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.removalOfLt

/-- info: 'TDLean.Core.Division.divide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.divide

/-- info: 'TDLean.Core.Division.divide_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.divide_spec

/-- info: 'TDLean.Core.Division.divide_thirteen_five' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.divide_thirteen_five

/-- info: 'TDLean.Core.Division.thirteen_div_five_agrees' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Division.thirteen_div_five_agrees

