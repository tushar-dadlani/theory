/-
  TDLean.Audit.ConstructiveWave951 -- axiom guards for: certificate data and a Boolean validity check for Weil positivity at support a (PxCert, pxCertChk, px_cert_sound); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilCert

/-! ### W951

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pxBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxBd

/-- info: 'TDLean.Constructive.Cx.pxGoodB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxGoodB

/-- info: 'TDLean.Constructive.Cx.px_goodB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_goodB

/-- info: 'TDLean.Constructive.Cx.pxHbB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxHbB

/-- info: 'TDLean.Constructive.Cx.px_hbB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_hbB

/-- info: 'TDLean.Constructive.Cx.PxCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PxCert

/-- info: 'TDLean.Constructive.Cx.pxCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxCertChk

/-- info: 'TDLean.Constructive.Cx.PWL.liftW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.liftW

/-- info: 'TDLean.Constructive.Cx.px_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_cert_sound

/-- info: 'TDLean.Constructive.Cx.px_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_cert_eps

/-- info: 'TDLean.Constructive.Cx.wc_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_nonneg_of

/-- info: 'TDLean.Constructive.Cx.px_cert_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_cert_nonneg
