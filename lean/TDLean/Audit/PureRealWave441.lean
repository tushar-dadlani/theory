/-
  TDLean.Audit.PureRealWave441 -- axiom guards for: PureReal H341 (CThetaBridge308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaBridge308

/-! ### PureReal H341 (CThetaBridge308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.Sx_rhoA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Sx_rhoA

/-- info: 'TDLean.PureReal.C.theta_br_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.theta_br_alg

/-- info: 'TDLean.PureReal.C.theta_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.theta_bridge

/-- info: 'TDLean.PureReal.C.theta_int_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.theta_int_bridge
