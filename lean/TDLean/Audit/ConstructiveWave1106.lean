/-
  TDLean.Audit.ConstructiveWave1106 -- axiom guards for: the moments of C − q as line integrals (qak, qt_mom, qt_hint_ge); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftT

/-! ### W1106

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qa_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qa_loc

/-- info: 'TDLean.Constructive.Cx.qa_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qa_dec

/-- info: 'TDLean.Constructive.Cx.qak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qak

/-- info: 'TDLean.Constructive.Cx.qa_fub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qa_fub

/-- info: 'TDLean.Constructive.Cx.qtF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtF

/-- info: 'TDLean.Constructive.Cx.qt_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_loc

/-- info: 'TDLean.Constructive.Cx.qt_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_dec

/-- info: 'TDLean.Constructive.Cx.qt_mom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_mom

/-- info: 'TDLean.Constructive.Cx.qt_dsum_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_dsum_mono

/-- info: 'TDLean.Constructive.Cx.qt_dlim_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_dlim_ge

/-- info: 'TDLean.Constructive.Cx.qt_piece_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_piece_nonneg

/-- info: 'TDLean.Constructive.Cx.qt_hint_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_hint_ge
