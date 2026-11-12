/-
  TDLean.Audit.PureRealWave291 -- axiom guards for: L2: log₂ by counting binary digits of powers, and every additive monotone functional computed by it.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.LogBits

/-! ### L2: log₂ by counting binary digits of powers, and every additive monotone functional computed by it

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.NLog.blen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.blen

/-- info: 'TDLean.PureReal.NLog.blen_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.blen_spec

/-- info: 'TDLean.PureReal.NLog.blen_zero_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.blen_zero_pow

/-- info: 'TDLean.PureReal.NLog.pow_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.pow_pow

/-- info: 'TDLean.PureReal.NLog.pow_lt_pow_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.pow_lt_pow_left

/-- info: 'TDLean.PureReal.NLog.cross' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.cross

/-- info: 'TDLean.PureReal.NLog.blen_cross' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.blen_cross

/-- info: 'TDLean.PureReal.NLog.seq_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NLog.seq_step

/-- info: 'TDLean.PureReal.R.log2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log2

/-- info: 'TDLean.PureReal.R.log2_seq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log2_seq_le

/-- info: 'TDLean.PureReal.R.log2_le_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log2_le_seq

/-- info: 'TDLean.PureReal.LogLike.log2_upper_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.log2_upper_aux

/-- info: 'TDLean.PureReal.LogLike.log2_lower_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.log2_lower_aux

/-- info: 'TDLean.PureReal.LogLike.log2_mul_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.log2_mul_aux

/-- info: 'TDLean.PureReal.LogLike.log2_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.log2_mul

/-- info: 'TDLean.PureReal.LogLike.one_of_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.one_of_mul_self

/-- info: 'TDLean.PureReal.Chi.ell_log2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_log2

/-- info: 'TDLean.PureReal.R.log2_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log2_two
