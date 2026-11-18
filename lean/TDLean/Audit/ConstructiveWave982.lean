/-
  TDLean.Audit.ConstructiveWave982 -- axiom guards for: the frontier cut over certificate generations 1–4 (FkCert, fk_cert_sound, WCutY, wcutY_iff, wcutY_wpos); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilCutY

/-! ### W982

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.FkCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkCert

/-- info: 'TDLean.Constructive.Cx.fkPrB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkPrB

/-- info: 'TDLean.Constructive.Cx.fkCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkCertChk

/-- info: 'TDLean.Constructive.Cx.fk_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cert_sound

/-- info: 'TDLean.Constructive.Cx.fk_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cert_eps

/-- info: 'TDLean.Constructive.Cx.fk_certChk_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_certChk_mk

/-- info: 'TDLean.Constructive.Cx.fk_chunks_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chunks_cons

/-- info: 'TDLean.Constructive.Cx.fk_chkB_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chkB_mk

/-- info: 'TDLean.Constructive.Cx.fk_chkC_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chkC_cons

/-- info: 'TDLean.Constructive.Cx.wcChkY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcChkY

/-- info: 'TDLean.Constructive.Cx.wcEpsY' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcEpsY

/-- info: 'TDLean.Constructive.Cx.wcY_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcY_sound

/-- info: 'TDLean.Constructive.Cx.wcY_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcY_eps

/-- info: 'TDLean.Constructive.Cx.WCutY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WCutY

/-- info: 'TDLean.Constructive.Cx.wcutY_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_iff

/-- info: 'TDLean.Constructive.Cx.wcutY_of_wcutX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_of_wcutX

/-- info: 'TDLean.Constructive.Cx.wcutY_of_chk4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_of_chk4

/-- info: 'TDLean.Constructive.Cx.wcutY_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_down

/-- info: 'TDLean.Constructive.Cx.wcutY_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_sound

/-- info: 'TDLean.Constructive.Cx.wcutY_wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcutY_wpos
