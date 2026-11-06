/-
  TDLean.Audit.PureRealWave54 -- axiom guards for: H16: apartness from zero and 1/z.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZero

/-! ### H16: apartness from zero and 1/z

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.posBound_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.posBound_of_ge

/-- info: 'TDLean.PureReal.R.lower_of_mul_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lower_of_mul_ge

/-- info: 'TDLean.PureReal.Q.abs_le_add_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_le_add_of

/-- info: 'TDLean.PureReal.R.abs_of_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_of_nonneg'

/-- info: 'TDLean.PureReal.C.Apart0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Apart0

/-- info: 'TDLean.PureReal.C.Apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Apart

/-- info: 'TDLean.PureReal.C.Apart0.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Apart0.congr

/-- info: 'TDLean.PureReal.C.abs_sq_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_sq_eqv

/-- info: 'TDLean.PureReal.C.sq_le_two_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_le_two_sq

/-- info: 'TDLean.PureReal.C.rate_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rate_sq_le

/-- info: 'TDLean.PureReal.C.normSq_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_lower

/-- info: 'TDLean.PureReal.C.normSqPB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSqPB

/-- info: 'TDLean.PureReal.C.invA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.invA

/-- info: 'TDLean.PureReal.C.mul_invA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_invA

/-- info: 'TDLean.PureReal.C.n1_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_conj

/-- info: 'TDLean.PureReal.C.n1_invA_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_invA_le

/-- info: 'TDLean.PureReal.C.exp_mul_exp_neg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_mul_exp_neg'
