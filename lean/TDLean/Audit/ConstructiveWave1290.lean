/-
  TDLean.Audit.ConstructiveWave1290 -- axiom guards for: the shift-¾ archimedean term for odd characters in Weierstrass form (gwPsi3); Move 21 family track

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFamOdd1

/-! ### W1290

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.khq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.khq

/-- info: 'TDLean.Constructive.Cx.khq_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.khq_nn

/-- info: 'TDLean.Constructive.Cx.wsA3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsA3

/-- info: 'TDLean.Constructive.Cx.wsT3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsT3

/-- info: 'TDLean.Constructive.Cx.ws3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws3_eq

/-- info: 'TDLean.Constructive.Cx.rE3_shift_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE3_shift_re

/-- info: 'TDLean.Constructive.Cx.rE_subh_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_subh_le

/-- info: 'TDLean.Constructive.Cx.ws3_bd4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws3_bd4

/-- info: 'TDLean.Constructive.Cx.ws3_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws3_loc

/-- info: 'TDLean.Constructive.Cx.gwsF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF3

/-- info: 'TDLean.Constructive.Cx.gwsF3_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF3_loc

/-- info: 'TDLean.Constructive.Cx.gws3_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gws3_tpb

/-- info: 'TDLean.Constructive.Cx.gwA3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwA3

/-- info: 'TDLean.Constructive.Cx.gwPsi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi3
