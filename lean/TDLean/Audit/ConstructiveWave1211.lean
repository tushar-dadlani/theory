/-
  TDLean.Audit.ConstructiveWave1211 -- axiom guards for: de Bruijn s strip lemma for real polynomials: the cosine step shrinks the zero strip (dbn_step, dbn_iter); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNStep

/-! ### W1211

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbn_qfalse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_qfalse

/-- info: 'TDLean.Constructive.Cx.dbn_qpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_qpos

/-- info: 'TDLean.Constructive.Cx.dbn_qsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_qsub

/-- info: 'TDLean.Constructive.Cx.dbn_lt_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_lt_gap

/-- info: 'TDLean.Constructive.Cx.dbn_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_sign

/-- info: 'TDLean.Constructive.Cx.dbStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbStep

/-- info: 'TDLean.Constructive.Cx.PReal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PReal

/-- info: 'TDLean.Constructive.Cx.PStrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PStrip

/-- info: 'TDLean.Constructive.Cx.dbStep_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbStep_eval

/-- info: 'TDLean.Constructive.Cx.dbStep_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbStep_length

/-- info: 'TDLean.Constructive.Cx.dbStep_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbStep_lead

/-- info: 'TDLean.Constructive.Cx.dbn_cshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cshift

/-- info: 'TDLean.Constructive.Cx.dbn_cshift'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cshift'

/-- info: 'TDLean.Constructive.Cx.dbStep_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbStep_real

/-- info: 'TDLean.Constructive.Cx.dbn_zero_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_zero_split

/-- info: 'TDLean.Constructive.Cx.dbn_conj_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_conj_zero

/-- info: 'TDLean.Constructive.Cx.dbn_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_step

/-- info: 'TDLean.Constructive.Cx.dbIter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbIter

/-- info: 'TDLean.Constructive.Cx.dbIter_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbIter_length

/-- info: 'TDLean.Constructive.Cx.dbIter_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbIter_lead

/-- info: 'TDLean.Constructive.Cx.dbIter_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbIter_real

/-- info: 'TDLean.Constructive.Cx.dbn_strip_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_strip_mono

/-- info: 'TDLean.Constructive.Cx.dbn_iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_iter
