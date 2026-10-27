/-
  TDLean.Audit.ConstructiveWave546 -- axiom guards for: W546: pigeonhole over residue classes and a list of distinct zeros, one per good window (Selberg C4).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeroList

/-! ### W546: pigeonhole over residue classes and a list of distinct zeros, one per good window (Selberg C4)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cntN_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cntN_ind

/-- info: 'TDLean.Constructive.Cx.argmaxN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.argmaxN

/-- info: 'TDLean.Constructive.Cx.cls_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_sum

/-- info: 'TDLean.Constructive.Cx.pigeon_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pigeon_cls

/-- info: 'TDLean.Constructive.Cx.zero_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_list

