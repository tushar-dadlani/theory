/-
  TDLean.Audit.PureRealWave94 -- axiom guards for: H54: CExpLog.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CExpLog

/-! ### H54: CExpLog

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.uciC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uciC

/-- info: 'TDLean.PureReal.C.elin_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.elin_alg

/-- info: 'TDLean.PureReal.C.abs_ofQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_ofQ_le

/-- info: 'TDLean.PureReal.C.clamp_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clamp_abs_le

/-- info: 'TDLean.PureReal.C.uci_clamp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_clamp

/-- info: 'TDLean.PureReal.C.lin_hasDerivRM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lin_hasDerivRM

/-- info: 'TDLean.PureReal.C.csub_alg2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.csub_alg2

/-- info: 'TDLean.PureReal.C.intI_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_const
