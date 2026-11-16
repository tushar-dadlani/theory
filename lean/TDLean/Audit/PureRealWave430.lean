/-
  TDLean.Audit.PureRealWave430 -- axiom guards for: PureReal H330 (CTuringCert308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringCert308

/-! ### PureReal H330 (CTuringCert308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.pi_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi_nonneg'

/-- info: 'TDLean.PureReal.C.tc_succ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tc_succ_le

/-- info: 'TDLean.PureReal.C.turing_cert_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_cert_alg
