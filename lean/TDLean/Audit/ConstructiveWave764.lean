/-
  TDLean.Audit.ConstructiveWave764 -- axiom guards for: the deficit (zeros of ξ counted by the winding number minus
  sign changes of Ξ on the line, with sign changes as data) and RH as "deficit zero" given height data
  (`Cx.deficit_iff`, a reformulation)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDeficit

/-! ### W764

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.SChg.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SChg.zero

/-- info: 'TDLean.Constructive.Cx.SChg.lz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SChg.lz

/-- info: 'TDLean.Constructive.Cx.SChg.ofZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SChg.ofZ

/-- info: 'TDLean.Constructive.Cx.SChg.ofZ'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SChg.ofZ'

/-- info: 'TDLean.Constructive.Cx.SList.le_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.le_count

/-- info: 'TDLean.Constructive.Cx.SList.deficit_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.deficit_add

/-- info: 'TDLean.Constructive.Cx.SList.deficit_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.deficit_zero

/-- info: 'TDLean.Constructive.Cx.SList.hdata_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.hdata_online

/-- info: 'TDLean.Constructive.Cx.SList.halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.halts

/-- info: 'TDLean.Constructive.Cx.SList.simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.simple

/-- info: 'TDLean.Constructive.Cx.SList.online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.online

/-- info: 'TDLean.Constructive.Cx.rh_of_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_of_full

/-- info: 'TDLean.Constructive.Cx.sc_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sc_der

/-- info: 'TDLean.Constructive.Cx.sc_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sc_local

/-- info: 'TDLean.Constructive.Cx.sc_fin_choice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sc_fin_choice

/-- info: 'TDLean.Constructive.Cx.SList.of_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SList.of_online

/-- info: 'TDLean.Constructive.Cx.deficit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deficit_iff

/-- info: 'TDLean.Constructive.Cx.deficit_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deficit_zero_iff
