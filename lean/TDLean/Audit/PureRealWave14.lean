/-
  TDLean.Audit.PureRealWave14 -- axiom guards for: C6, the logarithm by trisection, exp (log y) = y.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Log

/-! ### C6, the logarithm by trisection, exp (log y) = y

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.LogT.w' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w

/-- info: 'TDLean.PureReal.LogT.frac22_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.frac22_pos

/-- info: 'TDLean.PureReal.LogT.frac12_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.frac12_pos

/-- info: 'TDLean.PureReal.LogT.w_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_pos

/-- info: 'TDLean.PureReal.LogT.w_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_nonneg

/-- info: 'TDLean.PureReal.LogT.w_succ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_succ_le

/-- info: 'TDLean.PureReal.LogT.w_anti' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_anti

/-- info: 'TDLean.PureReal.LogT.w_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_two

/-- info: 'TDLean.PureReal.LogT.w_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_pow

/-- info: 'TDLean.PureReal.LogT.kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.kk

/-- info: 'TDLean.PureReal.LogT.w_kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.w_kk

/-- info: 'TDLean.PureReal.LogT.le_kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.le_kk

/-- info: 'TDLean.PureReal.LogT.third_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.third_lt

/-- info: 'TDLean.PureReal.LogT.Inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.Inv

/-- info: 'TDLean.PureReal.LogT.stepA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.stepA

/-- info: 'TDLean.PureReal.LogT.stepA_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.stepA_inv

/-- info: 'TDLean.PureReal.LogT.stepA_nest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.stepA_nest

/-- info: 'TDLean.PureReal.LogT.a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.a

/-- info: 'TDLean.PureReal.LogT.inv_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.inv_all

/-- info: 'TDLean.PureReal.LogT.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.step

/-- info: 'TDLean.PureReal.LogT.nest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.nest

/-- info: 'TDLean.PureReal.LogT.nest_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.nest_hi

/-- info: 'TDLean.PureReal.LogT.close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.close

/-- info: 'TDLean.PureReal.LogT.le_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.le_split

/-- info: 'TDLean.PureReal.LogT.kk_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.kk_mono

/-- info: 'TDLean.PureReal.LogT.reg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.reg

/-- info: 'TDLean.PureReal.R.logOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.logOf

/-- info: 'TDLean.PureReal.LogT.near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.near

/-- info: 'TDLean.PureReal.LogT.abs_le_A' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.abs_le_A

/-- info: 'TDLean.PureReal.LogT.ends_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.ends_in

/-- info: 'TDLean.PureReal.LogT.lim_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.lim_in

/-- info: 'TDLean.PureReal.LogT.le_add_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.le_add_abs

/-- info: 'TDLean.PureReal.LogT.abs_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogT.abs_swap

/-- info: 'TDLean.PureReal.R.exp_logOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_logOf

/-- info: 'TDLean.PureReal.R.logA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.logA

/-- info: 'TDLean.PureReal.R.one_le_logA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_logA

/-- info: 'TDLean.PureReal.R.log_bracket' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_bracket

/-- info: 'TDLean.PureReal.R.log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log

/-- info: 'TDLean.PureReal.R.exp_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_log
