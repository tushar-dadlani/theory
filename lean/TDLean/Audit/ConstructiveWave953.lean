/-
  TDLean.Audit.ConstructiveWave953 -- axiom guards for: the Weil frontier as a lower cut (WPos, WCut, wcut_down, wcut_sound); Move 11 phase B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilCut

/-! ### W953

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WPos

/-- info: 'TDLean.Constructive.Cx.wpos_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpos_down

/-- info: 'TDLean.Constructive.Cx.wcChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcChk

/-- info: 'TDLean.Constructive.Cx.wcEps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcEps

/-- info: 'TDLean.Constructive.Cx.wc_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_sound

/-- info: 'TDLean.Constructive.Cx.wc_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_eps

/-- info: 'TDLean.Constructive.Cx.WCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WCut

/-- info: 'TDLean.Constructive.Cx.wcut_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcut_of_chk

/-- info: 'TDLean.Constructive.Cx.wcut_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcut_down

/-- info: 'TDLean.Constructive.Cx.wcut_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcut_sound

/-- info: 'TDLean.Constructive.Cx.wcut_wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcut_wpos

/-- info: 'TDLean.Constructive.Cx.py_certChk_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_certChk_mk
