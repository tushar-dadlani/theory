/-
  TDLean.Audit.PureRealWave435 -- axiom guards for: PureReal H335 (CCount515308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCount515308

/-! ### PureReal H335 (CCount515308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.lpiB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lpiB

/-- info: 'TDLean.PureReal.C.lpi_le_B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lpi_le_B

/-- info: 'TDLean.PureReal.C.wLine_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wLine_resp

/-- info: 'TDLean.PureReal.C.phE_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phE_resp

/-- info: 'TDLean.PureReal.C.qinvN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qinvN

/-- info: 'TDLean.PureReal.C.qinv_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qinv_mul

/-- info: 'TDLean.PureReal.C.qinv_anti' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qinv_anti

/-- info: 'TDLean.PureReal.C.invSucc_prod_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.invSucc_prod_le

/-- info: 'TDLean.PureReal.C.xi_refl_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_refl_norm

/-- info: 'TDLean.PureReal.C.two_invSucc_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_invSucc_lt
