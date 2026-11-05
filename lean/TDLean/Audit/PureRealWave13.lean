/-
  TDLean.Audit.PureRealWave13 -- axiom guards for: C5, products of nonnegative reals and exp strictly increasing with witnesses.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ExpMono

/-! ### C5, products of nonnegative reals and exp strictly increasing with witnesses

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.sub_nonneg_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_nonneg_of_le

/-- info: 'TDLean.PureReal.Q.le_of_sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_sub_nonneg

/-- info: 'TDLean.PureReal.Q.invSucc_le_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.invSucc_le_of_pos

/-- info: 'TDLean.PureReal.Q.prod_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.prod_ge

/-- info: 'TDLean.PureReal.R.mul_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_nonneg

/-- info: 'TDLean.PureReal.R.mul_le_mul_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_le_mul_left

/-- info: 'TDLean.PureReal.Q.mul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_pos

/-- info: 'TDLean.PureReal.R.lt_of_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lt_of_add_le

/-- info: 'TDLean.PureReal.R.le_of_not_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_not_lt

/-- info: 'TDLean.PureReal.one_add_le_tay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_add_le_tay

/-- info: 'TDLean.PureReal.R.exp_ge_one_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_ge_one_add

/-- info: 'TDLean.PureReal.R.le_of_posBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_posBound

/-- info: 'TDLean.PureReal.R.exp_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_lt
