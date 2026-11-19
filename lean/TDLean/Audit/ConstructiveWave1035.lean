/-
  TDLean.Audit.ConstructiveWave1035 -- axiom guards for: chained moment runs (li_run_ball); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRun

/-! ### W1035

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liEnd

/-- info: 'TDLean.Constructive.Cx.liRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liRun

/-- info: 'TDLean.Constructive.Cx.liRnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liRnd

/-- info: 'TDLean.Constructive.Cx.liAccC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccC

/-- info: 'TDLean.Constructive.Cx.liAccR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccR

/-- info: 'TDLean.Constructive.Cx.liAcc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAcc

/-- info: 'TDLean.Constructive.Cx.liRun_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liRun_append

/-- info: 'TDLean.Constructive.Cx.liEnd_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liEnd_append

/-- info: 'TDLean.Constructive.Cx.liAccC_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccC_append

/-- info: 'TDLean.Constructive.Cx.liAccR_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccR_append

/-- info: 'TDLean.Constructive.Cx.li_InB_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_InB_shift

/-- info: 'TDLean.Constructive.Cx.li_rnd_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_rnd_ball

/-- info: 'TDLean.Constructive.Cx.liSc_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSc_add

/-- info: 'TDLean.Constructive.Cx.liEnd_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liEnd_gt

/-- info: 'TDLean.Constructive.Cx.li_run_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_run_ball

/-- info: 'TDLean.Constructive.Cx.liAccFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccFrom

/-- info: 'TDLean.Constructive.Cx.liChunkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChunkOK

/-- info: 'TDLean.Constructive.Cx.liAccFrom_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAccFrom_get

/-- info: 'TDLean.Constructive.Cx.liChunk_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liChunk_get
