/-
  TDLean.Audit.PureRealWave37 -- axiom guards for: F10: the certificate with reduced rationals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ZCertN

/-! ### F10: the certificate with reduced rationals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Z.absN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.absN

/-- info: 'TDLean.PureReal.Q.normC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.normC

/-- info: 'TDLean.PureReal.Q.normC_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.normC_eqv

/-- info: 'TDLean.PureReal.C.normB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normB

/-- info: 'TDLean.PureReal.C.inPB_normB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_normB

/-- info: 'TDLean.PureReal.C.sumBN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sumBN

/-- info: 'TDLean.PureReal.C.zp_boxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zp_boxN

/-- info: 'TDLean.PureReal.CE.boxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.boxN

/-- info: 'TDLean.PureReal.CE.boxN_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.boxN_sound

/-- info: 'TDLean.PureReal.C.n1_emS_boxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_emS_boxN

/-- info: 'TDLean.PureReal.C.SbOfN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.SbOfN

/-- info: 'TDLean.PureReal.C.KqOfN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.KqOfN

/-- info: 'TDLean.PureReal.C.corrBoxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.corrBoxN

/-- info: 'TDLean.PureReal.C.zLowN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zLowN

/-- info: 'TDLean.PureReal.C.ZOKN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ZOKN

/-- info: 'TDLean.PureReal.C.zokN_h0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zokN_h0

/-- info: 'TDLean.PureReal.C.zokN_hS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zokN_hS

/-- info: 'TDLean.PureReal.C.zokN_hσ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zokN_hσ

/-- info: 'TDLean.PureReal.C.zokN_hN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zokN_hN

/-- info: 'TDLean.PureReal.C.zcertN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcertN
