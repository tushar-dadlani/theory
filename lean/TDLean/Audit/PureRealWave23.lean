/-
  TDLean.Audit.PureRealWave23 -- axiom guards for: D4, the logarithm and modulus brackets of a term.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Modulus

/-! ### D4, the logarithm and modulus brackets of a term

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.not_le_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.not_le_of_lt

/-- info: 'TDLean.PureReal.R.lnatP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnatP

/-- info: 'TDLean.PureReal.R.exp_lnatP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_lnatP

/-- info: 'TDLean.PureReal.R.le_of_exp_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_exp_le

/-- info: 'TDLean.PureReal.R.log_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_lo

/-- info: 'TDLean.PureReal.R.log_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_hi

/-- info: 'TDLean.PureReal.R.lnatP_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnatP_nonneg

/-- info: 'TDLean.PureReal.R.exp_mul_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_mul_neg

/-- info: 'TDLean.PureReal.R.le_exp_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_exp_neg

/-- info: 'TDLean.PureReal.R.exp_neg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_le

/-- info: 'TDLean.PureReal.R.prod_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.prod_lo

/-- info: 'TDLean.PureReal.R.prod_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.prod_hi

/-- info: 'TDLean.PureReal.R.mod_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mod_lo

/-- info: 'TDLean.PureReal.R.mod_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mod_hi
