/-
  TDLean.Audit.PureRealWave65 -- axiom guards for: H27: CHoloCalc.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CHoloCalc

/-! ### H27: CHoloCalc

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.inv_rem_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_rem_algL

/-- info: 'TDLean.PureReal.C.inv_rem_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_rem_algR

/-- info: 'TDLean.PureReal.C.inv_rem_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_rem_alg

/-- info: 'TDLean.PureReal.C.addr_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addr_algL

/-- info: 'TDLean.PureReal.C.addr_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addr_algR

/-- info: 'TDLean.PureReal.C.addr_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addr_alg

/-- info: 'TDLean.PureReal.C.negr_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negr_algL

/-- info: 'TDLean.PureReal.C.negr_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negr_algR

/-- info: 'TDLean.PureReal.C.negr_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negr_alg

/-- info: 'TDLean.PureReal.C.const_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.const_algL

/-- info: 'TDLean.PureReal.C.const_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.const_algR

/-- info: 'TDLean.PureReal.C.const_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.const_alg

/-- info: 'TDLean.PureReal.C.Q.qn_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Q.qn_mul

/-- info: 'TDLean.PureReal.C.abs_ofQ_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_ofQ_mq

/-- info: 'TDLean.PureReal.C.uci_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_congr

/-- info: 'TDLean.PureReal.C.rmul_le2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rmul_le2

/-- info: 'TDLean.PureReal.C.hasDerivOnD_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hasDerivOnD_mono

/-- info: 'TDLean.PureReal.C.hasDerivOnD_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hasDerivOnD_congr

/-- info: 'TDLean.PureReal.C.const_hasDerivOnD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.const_hasDerivOnD

/-- info: 'TDLean.PureReal.C.one_le_mq1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_mq1

/-- info: 'TDLean.PureReal.C.zero_le_mq0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_le_mq0

/-- info: 'TDLean.PureReal.C.bd_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_add

/-- info: 'TDLean.PureReal.C.bd_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_mul

/-- info: 'TDLean.PureReal.C.bd_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_neg

/-- info: 'TDLean.PureReal.C.addD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addD

/-- info: 'TDLean.PureReal.C.negD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negD

/-- info: 'TDLean.PureReal.C.diff_le_of_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.diff_le_of_rem

/-- info: 'TDLean.PureReal.C.three_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.three_err

/-- info: 'TDLean.PureReal.C.two_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_err

/-- info: 'TDLean.PureReal.C.quad_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quad_small

/-- info: 'TDLean.PureReal.C.mulD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mulD

/-- info: 'TDLean.PureReal.C.inv_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_core

/-- info: 'TDLean.PureReal.C.invD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.invD

/-- info: 'TDLean.PureReal.C.HoloOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HoloOn

/-- info: 'TDLean.PureReal.C.HoloOn.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HoloOn.of

/-- info: 'TDLean.PureReal.C.holo_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_mono

/-- info: 'TDLean.PureReal.C.holo_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_congr

/-- info: 'TDLean.PureReal.C.holo_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_const

/-- info: 'TDLean.PureReal.C.holo_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_id

/-- info: 'TDLean.PureReal.C.holo_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_add

/-- info: 'TDLean.PureReal.C.holo_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_neg

/-- info: 'TDLean.PureReal.C.holo_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_mul

/-- info: 'TDLean.PureReal.C.inv_bdK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_bdK

/-- info: 'TDLean.PureReal.C.holo_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.holo_inv
