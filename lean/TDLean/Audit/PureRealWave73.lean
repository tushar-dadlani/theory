/-
  TDLean.Audit.PureRealWave73 -- axiom guards for: H35: CLineShift.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLineShift

/-! ### H35: CLineShift

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.tel3b_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel3b_algL

/-- info: 'TDLean.PureReal.C.tel3b_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel3b_algR

/-- info: 'TDLean.PureReal.C.tel3b_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel3b_alg

/-- info: 'TDLean.PureReal.C.tel0b_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel0b_algL

/-- info: 'TDLean.PureReal.C.tel0b_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel0b_algR

/-- info: 'TDLean.PureReal.C.tel0b_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel0b_alg

/-- info: 'TDLean.PureReal.C.shiftfin_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftfin_algL

/-- info: 'TDLean.PureReal.C.shiftfin_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftfin_algR

/-- info: 'TDLean.PureReal.C.shiftfin_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shiftfin_alg

/-- info: 'TDLean.PureReal.C.argW_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.argW_abs

/-- info: 'TDLean.PureReal.C.pcW_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pcW_uc

/-- info: 'TDLean.PureReal.C.uci_shiftR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_shiftR

/-- info: 'TDLean.PureReal.C.abs_add_le1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_add_le1

/-- info: 'TDLean.PureReal.C.qabs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qabs_le

/-- info: 'TDLean.PureReal.C.clamp_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clamp_self

/-- info: 'TDLean.PureReal.C.q_lt_one_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_lt_one_add

/-- info: 'TDLean.PureReal.C.q_abs_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_abs_q

/-- info: 'TDLean.PureReal.C.P_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.P_respects

/-- info: 'TDLean.PureReal.C.W_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.W_respects

/-- info: 'TDLean.PureReal.C.Bq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bq

/-- info: 'TDLean.PureReal.C.Tq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Tq

/-- info: 'TDLean.PureReal.C.piece_BT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piece_BT

/-- info: 'TDLean.PureReal.C.abs_sum_le2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_sum_le2

/-- info: 'TDLean.PureReal.C.R_sum_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R_sum_lo

/-- info: 'TDLean.PureReal.C.R_sum_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R_sum_hi

/-- info: 'TDLean.PureReal.C.shift_piece' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shift_piece

/-- info: 'TDLean.PureReal.C.tel3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel3_alg

/-- info: 'TDLean.PureReal.C.tel0_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tel0_alg

/-- info: 'TDLean.PureReal.C.dsum_tel_BT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_tel_BT

/-- info: 'TDLean.PureReal.C.Bq_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bq_small

/-- info: 'TDLean.PureReal.C.HInt_shiftQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_shiftQ
