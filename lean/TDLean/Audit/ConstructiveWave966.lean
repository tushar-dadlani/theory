/-
  TDLean.Audit.ConstructiveWave966 -- axiom guards for: the extended frontier cut over all certificate generations (WCertX, WCutX, wcutX_iff, wcutX_sound, wcutX_wpos); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilCutX

/-! ### W966

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wcChkX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcChkX

/-- info: 'TDLean.Constructive.Cx.wcEpsX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcEpsX

/-- info: 'TDLean.Constructive.Cx.wcX_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcX_sound

/-- info: 'TDLean.Constructive.Cx.wcX_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcX_eps

/-- info: 'TDLean.Constructive.Cx.WCutX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WCutX

/-- info: 'TDLean.Constructive.Cx.wcutX_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_iff

/-- info: 'TDLean.Constructive.Cx.wcutX_of_wcut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_of_wcut

/-- info: 'TDLean.Constructive.Cx.wcutX_of_chk3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_of_chk3

/-- info: 'TDLean.Constructive.Cx.wcutX_of_chkS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_of_chkS

/-- info: 'TDLean.Constructive.Cx.wcutX_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_down

/-- info: 'TDLean.Constructive.Cx.wcutX_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_sound

/-- info: 'TDLean.Constructive.Cx.wcutX_wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutX_wpos
