/-
  TDLean.Audit.PureRealWave41 -- axiom guards for: H3: additivity of integrals and FTC part 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.IntegralAdd

/-! ### H3: additivity of integrals and FTC part 1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Z.pos_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.pos_split

/-- info: 'TDLean.PureReal.Q.pos_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.pos_frac

/-- info: 'TDLean.PureReal.step_of_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_of_count

/-- info: 'TDLean.PureReal.pt_of_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_of_step

/-- info: 'TDLean.PureReal.R.RS_concat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_concat

/-- info: 'TDLean.PureReal.R.integral_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_add

/-- info: 'TDLean.PureReal.step_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_zero

/-- info: 'TDLean.PureReal.R.integral_local' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_local

/-- info: 'TDLean.PureReal.R.RS_congr_end' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_congr_end

/-- info: 'TDLean.PureReal.R.integral_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_congr

/-- info: 'TDLean.PureReal.Q.lt_add_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_add_of_pos

/-- info: 'TDLean.PureReal.Q.add_lt_of_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.add_lt_of_neg

/-- info: 'TDLean.PureReal.Q.eqv_zero_of_not_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.eqv_zero_of_not_lt

/-- info: 'TDLean.PureReal.ftcω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ftcω

/-- info: 'TDLean.PureReal.sub_self_add_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sub_self_add_eqv

/-- info: 'TDLean.PureReal.sub_add_self_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sub_add_self_eqv

/-- info: 'TDLean.PureReal.half_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.half_err

/-- info: 'TDLean.PureReal.R.ftc1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ftc1

/-- info: 'TDLean.PureReal.total_eqvQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.total_eqvQ

/-- info: 'TDLean.PureReal.R.integral_abs_le_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_abs_le_q
