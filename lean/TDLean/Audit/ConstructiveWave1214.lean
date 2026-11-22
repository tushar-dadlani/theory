/-
  TDLean.Audit.ConstructiveWave1214 -- axiom guards for: geometric series with explicit rates and the factorial coefficient bound (dbG, dbs_coef); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNSer

/-! ### W1214

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbg_q0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_q0

/-- info: 'TDLean.Constructive.Cx.dbg_q1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_q1

/-- info: 'TDLean.Constructive.Cx.dbg_tail0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_tail0

/-- info: 'TDLean.Constructive.Cx.dbg_tail1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_tail1

/-- info: 'TDLean.Constructive.Cx.dbg_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_tail

/-- info: 'TDLean.Constructive.Cx.dbg_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_close

/-- info: 'TDLean.Constructive.Cx.dbgμ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbgμ

/-- info: 'TDLean.Constructive.Cx.dbg_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbg_mod

/-- info: 'TDLean.Constructive.Cx.dbgSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbgSeq

/-- info: 'TDLean.Constructive.Cx.dbG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbG

/-- info: 'TDLean.Constructive.Cx.dbG_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbG_spec

/-- info: 'TDLean.Constructive.Cx.dbG_eqv_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbG_eqv_of

/-- info: 'TDLean.Constructive.Cx.dbG_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbG_congr

/-- info: 'TDLean.Constructive.Cx.dbG_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbG_le

/-- info: 'TDLean.Constructive.Cx.dbs_nfact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_nfact

/-- info: 'TDLean.Constructive.Cx.dbs_fact_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_fact_split

/-- info: 'TDLean.Constructive.Cx.dbs_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_coef
