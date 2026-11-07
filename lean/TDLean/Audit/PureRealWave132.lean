/-
  TDLean.Audit.PureRealWave132 -- axiom guards for: H92: CExactIVT.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CExactIVT

/-! ### H92: CExactIVT

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.aux_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aux_le

/-- info: 'TDLean.PureReal.C.two_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_inv

/-- info: 'TDLean.PureReal.C.lo_of_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lo_of_abs

/-- info: 'TDLean.PureReal.C.hi_of_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hi_of_abs

/-- info: 'TDLean.PureReal.C.inv_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_lt

/-- info: 'TDLean.PureReal.C.inv_not_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_not_le

/-- info: 'TDLean.PureReal.C.sign_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sign_pos

/-- info: 'TDLean.PureReal.C.sign_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sign_neg

/-- info: 'TDLean.PureReal.C.LocNZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LocNZ

/-- info: 'TDLean.PureReal.C.bstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bstep

/-- info: 'TDLean.PureReal.C.biv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.biv

/-- info: 'TDLean.PureReal.C.qtq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qtq

/-- info: 'TDLean.PureReal.C.BInv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.BInv

/-- info: 'TDLean.PureReal.C.quarter_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quarter_pos

/-- info: 'TDLean.PureReal.C.e_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_left

/-- info: 'TDLean.PureReal.C.e_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_right

/-- info: 'TDLean.PureReal.C.e_len_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_len_left

/-- info: 'TDLean.PureReal.C.e_len_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_len_right

/-- info: 'TDLean.PureReal.C.e_a0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_a0

/-- info: 'TDLean.PureReal.C.e_ay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_ay

/-- info: 'TDLean.PureReal.C.ql_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ql_left

/-- info: 'TDLean.PureReal.C.ql_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ql_right

/-- info: 'TDLean.PureReal.C.ql_len_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ql_len_left

/-- info: 'TDLean.PureReal.C.ql_len_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ql_len_right

/-- info: 'TDLean.PureReal.C.le_of_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_of_len

/-- info: 'TDLean.PureReal.C.bstep_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bstep_spec

/-- info: 'TDLean.PureReal.C.biv_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.biv_inv

/-- info: 'TDLean.PureReal.C.biv_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.biv_mono

/-- info: 'TDLean.PureReal.C.pw34' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw34

/-- info: 'TDLean.PureReal.C.pw34_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw34_succ

/-- info: 'TDLean.PureReal.C.e_pw0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_pw0

/-- info: 'TDLean.PureReal.C.biv_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.biv_len

/-- info: 'TDLean.PureReal.C.pw34_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw34_nonneg

/-- info: 'TDLean.PureReal.C.pw34_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw34_step

/-- info: 'TDLean.PureReal.C.pw34_3m' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw34_3m

/-- info: 'TDLean.PureReal.C.bμ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bμ

/-- info: 'TDLean.PureReal.C.qKL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qKL

/-- info: 'TDLean.PureReal.C.len_mu' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.len_mu

/-- info: 'TDLean.PureReal.C.absdiff_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.absdiff_le

/-- info: 'TDLean.PureReal.C.bseq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bseq

/-- info: 'TDLean.PureReal.C.exactZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exactZ

/-- info: 'TDLean.PureReal.C.one_mul_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_mul_inv

/-- info: 'TDLean.PureReal.C.absQ_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.absQ_le'

/-- info: 'TDLean.PureReal.C.le_add_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_add_abs

/-- info: 'TDLean.PureReal.C.le_dbl1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_dbl1

/-- info: 'TDLean.PureReal.C.exact_ivt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exact_ivt
