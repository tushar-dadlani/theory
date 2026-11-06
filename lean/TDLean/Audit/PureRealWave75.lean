/-
  TDLean.Audit.PureRealWave75 -- axiom guards for: H37: CLineReal.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLineReal

/-! ### H37: CLineReal

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.abs_between' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_between

/-- info: 'TDLean.PureReal.R.le_of_abs_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_abs_sub

/-- info: 'TDLean.PureReal.qlt_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qlt_congr

/-- info: 'TDLean.PureReal.q_half_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.q_half_lt

/-- info: 'TDLean.PureReal.q_e_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.q_e_facts

/-- info: 'TDLean.PureReal.R.exists_rat_near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exists_rat_near

/-- info: 'TDLean.PureReal.C.close_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.close_algL

/-- info: 'TDLean.PureReal.C.close_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.close_algR

/-- info: 'TDLean.PureReal.C.close_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.close_alg

/-- info: 'TDLean.PureReal.C.dsum_subL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_subL

/-- info: 'TDLean.PureReal.C.dsum_norm_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_norm_const

/-- info: 'TDLean.PureReal.C.HInt_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_close

/-- info: 'TDLean.PureReal.C.lint_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lint_err

/-- info: 'TDLean.PureReal.C.LInt_shiftR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LInt_shiftR

/-- info: 'TDLean.PureReal.C.decay_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.decay_congr

/-- info: 'TDLean.PureReal.C.mq_pow_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_pow_succ

/-- info: 'TDLean.PureReal.C.LInt_shift_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LInt_shift_pow
