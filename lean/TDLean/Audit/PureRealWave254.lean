/-
  TDLean.Audit.PureRealWave254 -- axiom guards for: PureReal H214 (CEMTail308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMTail308

/-! ### PureReal H214 (CEMTail308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.tl_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tl_re1

/-- info: 'TDLean.PureReal.C.rpow_shift4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow_shift4

/-- info: 'TDLean.PureReal.C.inv_cancel_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_cancel_alg

/-- info: 'TDLean.PureReal.C.emK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emK

/-- info: 'TDLean.PureReal.C.mq_inv_le1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_inv_le1

/-- info: 'TDLean.PureReal.C.tl_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tl_re2

/-- info: 'TDLean.PureReal.C.tl_re3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tl_re3

/-- info: 'TDLean.PureReal.C.emterm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_le

/-- info: 'TDLean.PureReal.C.emtail_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emtail_dbound

/-- info: 'TDLean.PureReal.C.zetaEK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaEK
