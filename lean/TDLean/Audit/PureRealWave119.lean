/-
  TDLean.Audit.PureRealWave119 -- axiom guards for: H79: CIdentity2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CIdentity2

/-! ### H79: CIdentity2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.deriv_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_resp

/-- info: 'TDLean.PureReal.C.quarter_le_DB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quarter_le_DB

/-- info: 'TDLean.PureReal.C.zero_spread' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_spread

/-- info: 'TDLean.PureReal.C.tri_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tri_algL

/-- info: 'TDLean.PureReal.C.tri_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tri_algR

/-- info: 'TDLean.PureReal.C.tri_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tri_alg

/-- info: 'TDLean.PureReal.C.chain_spread' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.chain_spread
