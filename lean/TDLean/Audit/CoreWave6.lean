/-
  TDLean.Audit.CoreWave6 -- axiom guards for: Constructive arithmetic core -- division and addition (division as repeated subtraction).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.DivAdd
import TDLean.Core.DivAddCore

/-! ### Constructive arithmetic core -- division and addition (division as repeated subtraction)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.DivAddCore.copies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.copies

/-- info: 'TDLean.Core.DivAddCore.count_copies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.count_copies

/-- info: 'TDLean.Core.DivAddCore.SubDiv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv

/-- info: 'TDLean.Core.DivAddCore.SubDiv.quotCount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.quotCount

/-- info: 'TDLean.Core.DivAddCore.SubDiv.remCount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.remCount

/-- info: 'TDLean.Core.DivAddCore.IsPrimeDA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.IsPrimeDA

/-- info: 'TDLean.Core.DivAddCore.split13Fwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.split13Fwd

/-- info: 'TDLean.Core.DivAddCore.split13Bwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.split13Bwd

/-- info: 'TDLean.Core.DivAddCore.thirteenCopies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.thirteenCopies

/-- info: 'TDLean.Core.DivAddCore.thirteenSubFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.thirteenSubFive

/-- info: 'TDLean.Core.DivAddCore.thirteen_sub_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.thirteen_sub_five

/-- info: 'TDLean.Core.DivAddCore.tenSubFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.tenSubFive

/-- info: 'TDLean.Core.DivAddCore.ten_sub_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.ten_sub_five

/-- info: 'TDLean.Core.DivAddCore.threeSubFive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.threeSubFive

/-- info: 'TDLean.Core.DivAddCore.three_sub_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.three_sub_five

/-- info: 'TDLean.Core.DivAdd.copiesGrid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.copiesGrid

/-- info: 'TDLean.Core.DivAdd.sumLeft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.sumLeft

/-- info: 'TDLean.Core.DivAdd.gridCopies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.gridCopies

/-- info: 'TDLean.Core.DivAdd.ofDivision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.ofDivision

/-- info: 'TDLean.Core.DivAdd.subDivide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.subDivide

/-- info: 'TDLean.Core.DivAdd.subDivide_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.subDivide_spec

/-- info: 'TDLean.Core.DivAdd.thirteen_sub_five_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.thirteen_sub_five_agrees

/-- info: 'TDLean.Core.DivAdd.isPrimeDA_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAdd.isPrimeDA_iff


/-- info: 'TDLean.Core.DivAddCore.SubDiv.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.spec

/-- info: 'TDLean.Core.DivAddCore.SubDiv.count_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.count_eq

/-- info: 'TDLean.Core.DivAddCore.SubDiv.toDivision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.toDivision

/-- info: 'TDLean.Core.DivAddCore.SubDiv.toDivision_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.DivAddCore.SubDiv.toDivision_counts
