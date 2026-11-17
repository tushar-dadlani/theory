/-
  TDLean.Audit.PureRealWave578 -- axiom guards for: PureReal H478 (PRamGram).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamGram

/-! ### PureReal H478 (PRamGram)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.gramCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.gramCert

/-- info: 'TDLean.PureReal.Ram.gram_psd_of_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.gram_psd_of_cert

/-- info: 'TDLean.PureReal.Ram.gram_psd_of_cert_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.gram_psd_of_cert_q
