/-
  TDLean.Audit.ConstructiveWave1145 -- axiom guards for: the mean-zero frontier cut, sound with a uniform margin (fz_cert_sound, WCutZ, wcutZ_sound); Move 16 H2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddCut

/-! ### W1145

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.FzCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FzCert

/-- info: 'TDLean.Constructive.Cx.FzCert.c0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FzCert.c0

/-- info: 'TDLean.Constructive.Cx.fzCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzCertChk

/-- info: 'TDLean.Constructive.Cx.fz_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_cert_sound

/-- info: 'TDLean.Constructive.Cx.fz_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_cert_eps

/-- info: 'TDLean.Constructive.Cx.fz_certChk_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_certChk_mk

/-- info: 'TDLean.Constructive.Cx.fz_chunks_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_chunks_cons

/-- info: 'TDLean.Constructive.Cx.fz_chkB_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_chkB_mk

/-- info: 'TDLean.Constructive.Cx.fz_chkC_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_chkC_cons

/-- info: 'TDLean.Constructive.Cx.WPosZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WPosZ

/-- info: 'TDLean.Constructive.Cx.wposZ_of_wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wposZ_of_wpos

/-- info: 'TDLean.Constructive.Cx.wposZ_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wposZ_down

/-- info: 'TDLean.Constructive.Cx.wcChkZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcChkZ

/-- info: 'TDLean.Constructive.Cx.wcEpsZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcEpsZ

/-- info: 'TDLean.Constructive.Cx.wcZ_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcZ_sound

/-- info: 'TDLean.Constructive.Cx.wcZ_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcZ_eps

/-- info: 'TDLean.Constructive.Cx.WCutZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WCutZ

/-- info: 'TDLean.Constructive.Cx.wcutZ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_iff

/-- info: 'TDLean.Constructive.Cx.wcutZ_of_wcutY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_of_wcutY

/-- info: 'TDLean.Constructive.Cx.wcutZ_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_of_chk

/-- info: 'TDLean.Constructive.Cx.wcutZ_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_down

/-- info: 'TDLean.Constructive.Cx.wcutZ_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_sound

/-- info: 'TDLean.Constructive.Cx.wcutZ_wposZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutZ_wposZ
