/-
  TDLean.Audit.ConstructiveWave962 -- axiom guards for: oscillatory extension pairs in the dual certificate (WbY, wy_int, wb_pos3); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilOsc

/-! ### W962

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WbY' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WbY

/-- info: 'TDLean.Constructive.Cx.wy_absp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wy_absp

/-- info: 'TDLean.Constructive.Cx.wyK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyK

/-- info: 'TDLean.Constructive.Cx.wyA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyA

/-- info: 'TDLean.Constructive.Cx.wyK_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyK_loc

/-- info: 'TDLean.Constructive.Cx.wyK_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyK_dec

/-- info: 'TDLean.Constructive.Cx.wyK_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyK_int

/-- info: 'TDLean.Constructive.Cx.wyA_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyA_loc

/-- info: 'TDLean.Constructive.Cx.wyA_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyA_dec

/-- info: 'TDLean.Constructive.Cx.wyA_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyA_int

/-- info: 'TDLean.Constructive.Cx.wyS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyS

/-- info: 'TDLean.Constructive.Cx.wyS_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyS_loc

/-- info: 'TDLean.Constructive.Cx.wyS_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wyS_dec

/-- info: 'TDLean.Constructive.Cx.wy_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wy_int

/-- info: 'TDLean.Constructive.Cx.wbF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF3

/-- info: 'TDLean.Constructive.Cx.wbF3_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF3_loc

/-- info: 'TDLean.Constructive.Cx.wbF3_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF3_dec

/-- info: 'TDLean.Constructive.Cx.wbF3_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF3_int

/-- info: 'TDLean.Constructive.Cx.wb_main3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_main3

/-- info: 'TDLean.Constructive.Cx.wtY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtY

/-- info: 'TDLean.Constructive.Cx.wbWt3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbWt3

/-- info: 'TDLean.Constructive.Cx.wtY_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtY_pt

/-- info: 'TDLean.Constructive.Cx.wbF3_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF3_pt

/-- info: 'TDLean.Constructive.Cx.wb_hpt3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_hpt3

/-- info: 'TDLean.Constructive.Cx.wb_pos3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_pos3
