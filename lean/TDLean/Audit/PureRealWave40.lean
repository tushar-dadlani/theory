/-
  TDLean.Audit.PureRealWave40 -- axiom guards for: H2: the integral of a uniformly continuous function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.IntegralUC

/-! ### H2: the integral of a uniformly continuous function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.sumR_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_congr

/-- info: 'TDLean.PureReal.R.sumR_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_sub

/-- info: 'TDLean.PureReal.R.sumR_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_split

/-- info: 'TDLean.PureReal.R.sumR_nest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_nest

/-- info: 'TDLean.PureReal.R.sumR_const_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_const_mul

/-- info: 'TDLean.PureReal.step_refine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_refine

/-- info: 'TDLean.PureReal.pt_refine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_refine

/-- info: 'TDLean.PureReal.pt_dist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_dist

/-- info: 'TDLean.PureReal.R.UCOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.UCOn

/-- info: 'TDLean.PureReal.R.abs_ofQ_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_ofQ_sub_le

/-- info: 'TDLean.PureReal.R.RS_refine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_refine

/-- info: 'TDLean.PureReal.R.RS_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS_close

/-- info: 'TDLean.PureReal.wmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.wmax

/-- info: 'TDLean.PureReal.le_wmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_wmax

/-- info: 'TDLean.PureReal.wmax_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.wmax_mono

/-- info: 'TDLean.PureReal.intK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.intK

/-- info: 'TDLean.PureReal.intN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.intN

/-- info: 'TDLean.PureReal.intN_mesh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.intN_mesh

/-- info: 'TDLean.PureReal.intK_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.intK_mono

/-- info: 'TDLean.PureReal.two_err_cB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.two_err_cB

/-- info: 'TDLean.PureReal.R.intSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.intSeq

/-- info: 'TDLean.PureReal.R.integral' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral

/-- info: 'TDLean.PureReal.one_le_ceilQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_le_ceilQ

/-- info: 'TDLean.PureReal.R.integral_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_spec

/-- info: 'TDLean.PureReal.R.integral_eq_of_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_eq_of_deriv
