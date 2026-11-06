/-
  TDLean.Audit.PureRealWave91 -- axiom guards for: H51: CGauss.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGauss

/-! ### H51: CGauss

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.add_neg_self'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_neg_self'

/-- info: 'TDLean.PureReal.mq_succ_eqv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mq_succ_eqv'

/-- info: 'TDLean.PureReal.R.pw_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw_mono

/-- info: 'TDLean.PureReal.R.pw_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw_gap

/-- info: 'TDLean.PureReal.R.exp_gap2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_gap2

/-- info: 'TDLean.PureReal.R.exp_neg_mq_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_mq_mul

/-- info: 'TDLean.PureReal.R.gauss_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.gauss_pt

/-- info: 'TDLean.PureReal.C.n_lt_two_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n_lt_two_pow

/-- info: 'TDLean.PureReal.C.n_le_two_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n_le_two_pow

/-- info: 'TDLean.PureReal.C.lnat_le_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lnat_le_pow

/-- info: 'TDLean.PureReal.C.lnat_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lnat_abs

/-- info: 'TDLean.PureReal.C.ga_dif_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_dif_alg

/-- info: 'TDLean.PureReal.C.ga_rx_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_rx_alg

/-- info: 'TDLean.PureReal.C.ga_exl_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_exl_alg

/-- info: 'TDLean.PureReal.C.ga_negr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_negr

/-- info: 'TDLean.PureReal.C.zs2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zs2

/-- info: 'TDLean.PureReal.C.ns2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ns2

/-- info: 'TDLean.PureReal.C.ga_solve' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_solve

/-- info: 'TDLean.PureReal.C.re_ofR_mul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_ofR_mul_le

/-- info: 'TDLean.PureReal.C.gaG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaG

/-- info: 'TDLean.PureReal.C.gaD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaD

/-- info: 'TDLean.PureReal.C.gaG_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaG_real

/-- info: 'TDLean.PureReal.C.gaD_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaD_re

/-- info: 'TDLean.PureReal.C.gaG_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaG_norm

/-- info: 'TDLean.PureReal.C.gauss_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_right

/-- info: 'TDLean.PureReal.C.gauss_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_left

/-- info: 'TDLean.PureReal.C.ga_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_real
