/-
  TDLean.Audit.PureRealWave232 -- axiom guards for: PureReal H192 (CMisc308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMisc308

/-! ### PureReal H192 (CMisc308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.lq_one_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lq_one_le

/-- info: 'TDLean.PureReal.C.norm_neg_one_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_neg_one_le

/-- info: 'TDLean.PureReal.C.ru_conj1L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ru_conj1L

/-- info: 'TDLean.PureReal.C.ru_conj1R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ru_conj1R

/-- info: 'TDLean.PureReal.C.ru_conj1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ru_conj1

/-- info: 'TDLean.PureReal.C.conj_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_pow

/-- info: 'TDLean.PureReal.C.bc_assocL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bc_assocL

/-- info: 'TDLean.PureReal.C.bc_assocR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bc_assocR

/-- info: 'TDLean.PureReal.C.bc_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bc_assoc

/-- info: 'TDLean.PureReal.C.E1_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.E1_pos

/-- info: 'TDLean.PureReal.C.R.lt_of_le_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.lt_of_le_q

/-- info: 'TDLean.PureReal.C.in_re_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.in_re_abs

/-- info: 'TDLean.PureReal.C.in_im_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.in_im_abs

/-- info: 'TDLean.PureReal.C.abs_negq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_negq_le

/-- info: 'TDLean.PureReal.C.in_pbox_gen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.in_pbox_gen

/-- info: 'TDLean.PureReal.C.R.log_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.log_mono

/-- info: 'TDLean.PureReal.C.log_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_gap
