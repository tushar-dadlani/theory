/-
  TDLean.Audit.ConstructiveWave880 -- axiom guards for: the Gram interval certificate in the Constructive tower, transferred through the R8 bridge (InBoxC, gram_psd_cx); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGramCert

/-! ### W880

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.InBoxRowC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InBoxRowC

/-- info: 'TDLean.Constructive.Cx.InBoxC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InBoxC

/-- info: 'TDLean.Constructive.Cx.innerC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.innerC

/-- info: 'TDLean.Constructive.Cx.qfC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfC

/-- info: 'TDLean.Constructive.Cx.le_of_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_box

/-- info: 'TDLean.Constructive.Cx.ge_of_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_of_box

/-- info: 'TDLean.Constructive.Cx.box_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_row

/-- info: 'TDLean.Constructive.Cx.box_mat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_mat

/-- info: 'TDLean.Constructive.Cx.toR_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.toR_zero

/-- info: 'TDLean.Constructive.Cx.toR_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.toR_inner

/-- info: 'TDLean.Constructive.Cx.toR_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.toR_qf

/-- info: 'TDLean.Constructive.Cx.map_len'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.map_len'

/-- info: 'TDLean.Constructive.Cx.gram_psd_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gram_psd_cx
