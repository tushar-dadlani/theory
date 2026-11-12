/-
  TDLean.Audit.PureRealWave290 -- axiom guards for: L1: the logarithm is forced by order and multiplication on the factor lattice (monotone log-height, Hölder uniqueness).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.LogOrder

/-! ### L1: the logarithm is forced by order and multiplication on the factor lattice (monotone log-height, Hölder uniqueness)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.NLog.lt_pow_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.lt_pow_succ

/-- info: 'TDLean.PureReal.NLog.flogF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.flogF

/-- info: 'TDLean.PureReal.NLog.flogF_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.flogF_succ

/-- info: 'TDLean.PureReal.NLog.flogF_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.flogF_spec

/-- info: 'TDLean.PureReal.NLog.flog' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.flog

/-- info: 'TDLean.PureReal.NLog.flog_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.flog_spec

/-- info: 'TDLean.PureReal.LogLike' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike

/-- info: 'TDLean.PureReal.LogLike.vpow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.vpow

/-- info: 'TDLean.PureReal.LogLike.eval_vpow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eval_vpow

/-- info: 'TDLean.PureReal.LogLike.le_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.le_bound

/-- info: 'TDLean.PureReal.LogLike.le_of_scaled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.le_of_scaled

/-- info: 'TDLean.PureReal.LogLike.eqv_zero_of_double' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eqv_zero_of_double

/-- info: 'TDLean.PureReal.LogLike.mul_right_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.mul_right_cancel

/-- info: 'TDLean.PureReal.LogLike.holder_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.holder_step

/-- info: 'TDLean.PureReal.LogLike.tay_geom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.tay_geom

/-- info: 'TDLean.PureReal.LogLike.exp_invSucc_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.exp_invSucc_le

/-- info: 'TDLean.PureReal.Chi.ell_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_mono

/-- info: 'TDLean.PureReal.Chi.ell_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_gap

/-- info: 'TDLean.PureReal.Chi.ell_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_lt

/-- info: 'TDLean.PureReal.Chi.le_of_ell_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.le_of_ell_le

/-- info: 'TDLean.PureReal.Chi.ell_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_inj

/-- info: 'TDLean.PureReal.Chi.ell_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_pos

/-- info: 'TDLean.PureReal.Chi.one_lt_eval_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.one_lt_eval_two

/-- info: 'TDLean.PureReal.Chi.ell_two_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_two_pos

/-- info: 'TDLean.PureReal.Chi.ell_two_posBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_two_posBound

/-- info: 'TDLean.PureReal.Chi.ell_logLike' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_logLike

/-- info: 'TDLean.PureReal.LogLike.respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.respects

/-- info: 'TDLean.PureReal.LogLike.map_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.map_one

/-- info: 'TDLean.PureReal.LogLike.nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.nonneg

/-- info: 'TDLean.PureReal.LogLike.map_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.map_pow

/-- info: 'TDLean.PureReal.LogLike.cut' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.cut

/-- info: 'TDLean.PureReal.LogLike.holder_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.holder_le

/-- info: 'TDLean.PureReal.LogLike.holder' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.holder

/-- info: 'TDLean.PureReal.LogLike.holder_ell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.holder_ell

/-- info: 'TDLean.PureReal.LogLike.scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.scale

/-- info: 'TDLean.PureReal.LogLike.eq_scale_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eq_scale_aux

/-- info: 'TDLean.PureReal.LogLike.eq_scale_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eq_scale_mul
