/-
  TDLean.Audit.ConstructiveWave1041 -- axiom guards for: the Li certificate checked by the kernel (liCert_ok); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiCertData

/-! ### W1041

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liCmH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCmH

/-- info: 'TDLean.Constructive.Cx.liCm0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCm0

/-- info: 'TDLean.Constructive.Cx.liCrH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCrH

/-- info: 'TDLean.Constructive.Cx.liCr0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCr0

/-- info: 'TDLean.Constructive.Cx.liCct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCct

/-- info: 'TDLean.Constructive.Cx.liCcr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCcr

/-- info: 'TDLean.Constructive.Cx.liCgh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCgh

/-- info: 'TDLean.Constructive.Cx.liCps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCps

/-- info: 'TDLean.Constructive.Cx.liCE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCE

/-- info: 'TDLean.Constructive.Cx.liCsb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCsb

/-- info: 'TDLean.Constructive.Cx.liCD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCD

/-- info: 'TDLean.Constructive.Cx.liCert_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCert_ok
