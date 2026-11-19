/-
  TDLean.Audit.ConstructiveWave1042 -- axiom guards for: the first hundred Li coefficients (as defined from theta moments) are positive (li_pos_100); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiPos

/-! ### W1042

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LCh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LCh

/-- info: 'TDLean.Constructive.Cx.liJoin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liJoin

/-- info: 'TDLean.Constructive.Cx.liChunksOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChunksOK

/-- info: 'TDLean.Constructive.Cx.liChEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChEnd

/-- info: 'TDLean.Constructive.Cx.liChSumC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChSumC

/-- info: 'TDLean.Constructive.Cx.liChSumR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChSumR

/-- info: 'TDLean.Constructive.Cx.li_chunks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_chunks

/-- info: 'TDLean.Constructive.Cx.li_mom_ballL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_mom_ballL

/-- info: 'TDLean.Constructive.Cx.li_re_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_re_ball

/-- info: 'TDLean.Constructive.Cx.liChH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChH

/-- info: 'TDLean.Constructive.Cx.liChH_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChH_ok

/-- info: 'TDLean.Constructive.Cx.liChZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChZ

/-- info: 'TDLean.Constructive.Cx.liChZ_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChZ_ok

/-- info: 'TDLean.Constructive.Cx.liChH_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChH_run

/-- info: 'TDLean.Constructive.Cx.liChZ_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChZ_run

/-- info: 'TDLean.Constructive.Cx.liTab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab

/-- info: 'TDLean.Constructive.Cx.liTab_ok0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab_ok0

/-- info: 'TDLean.Constructive.Cx.liTab_ok1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab_ok1

/-- info: 'TDLean.Constructive.Cx.liTab_ok2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab_ok2

/-- info: 'TDLean.Constructive.Cx.liTab_ok3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab_ok3

/-- info: 'TDLean.Constructive.Cx.liTab_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liTab_all

/-- info: 'TDLean.Constructive.Cx.li_hmom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_hmom

/-- info: 'TDLean.Constructive.Cx.liLowQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liLowQ

/-- info: 'TDLean.Constructive.Cx.li_pos_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pos_100
