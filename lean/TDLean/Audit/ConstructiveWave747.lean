/-
  TDLean.Audit.ConstructiveWave747 -- axiom guards for: L3, a window checker with a soundness proof, and the windows 14-15 and 25-26 (W747).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindow14
import TDLean.Constructive.CxWindow25

/-! ### W747

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.InWin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InWin

/-- info: 'TDLean.Constructive.Cx.WinData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WinData

/-- info: 'TDLean.Constructive.Cx.chkW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkW

/-- info: 'TDLean.Constructive.Cx.chkW_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkW_of

/-- info: 'TDLean.Constructive.Cx.chkW_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkW_cover

/-- info: 'TDLean.Constructive.Cx.chkW_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkW_sound

/-- info: 'TDLean.Constructive.Cx.qtW14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtW14

/-- info: 'TDLean.Constructive.Cx.qtW14_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtW14_ok

/-- info: 'TDLean.Constructive.Cx.win14_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win14_ok

/-- info: 'TDLean.Constructive.Cx.win14_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win14_rh

/-- info: 'TDLean.Constructive.Cx.qtW25' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtW25

/-- info: 'TDLean.Constructive.Cx.qtW25_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtW25_ok

/-- info: 'TDLean.Constructive.Cx.win25_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win25_ok

/-- info: 'TDLean.Constructive.Cx.win25_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win25_rh
