/-
  TDLean.Audit.PureRealWave574 -- axiom guards for: PureReal H474 (PRamPrimeErr).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamPrimeErr

/-! ### PureReal H474 (PRamPrimeErr)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.hc_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hc_succ

/-- info: 'TDLean.PureReal.Ram.hc_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hc_mono

/-- info: 'TDLean.PureReal.Ram.qp_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp_le

/-- info: 'TDLean.PureReal.Ram.zq_le_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_le_nat

/-- info: 'TDLean.PureReal.Ram.eN_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.eN_le

/-- info: 'TDLean.PureReal.Ram.cts_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cts_le

/-- info: 'TDLean.PureReal.Ram.errN_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.errN_le
