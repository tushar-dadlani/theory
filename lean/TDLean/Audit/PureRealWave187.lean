/-
  TDLean.Audit.PureRealWave187 -- axiom guards for: PureReal H147 (CHoloBase308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CHoloBase308

/-! ### PureReal H147 (CHoloBase308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.bk3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bk3

/-- info: 'TDLean.PureReal.C.neg_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_abs_le

/-- info: 'TDLean.PureReal.C.qinv_qn_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qinv_qn_le

/-- info: 'TDLean.PureReal.C.qn_qinv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qn_qinv_le

/-- info: 'TDLean.PureReal.C.uci_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_mul

/-- info: 'TDLean.PureReal.C.qlip_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qlip_alg

/-- info: 'TDLean.PureReal.C.deriv_lip_dep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_lip_dep
