/-
  TDLean.Audit.ConstructiveNatLogSqrt -- axiom guards for: Choice-free Nat.log / Nat.sqrt (Core.NatLogSqrt).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.NatLogSqrt

/-! ### Choice-free Nat.log / Nat.sqrt (Core.NatLogSqrt)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.NatLogSqrt.mul_self_le_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.mul_self_le_mul_self

/-- info: 'TDLean.Core.NatLogSqrt.mul_self_lt_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.mul_self_lt_mul_self

/-- info: 'TDLean.Core.NatLogSqrt.lt_of_mul_self_lt_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_of_mul_self_lt_mul_self

/-- info: 'TDLean.Core.NatLogSqrt.le_of_mul_self_le_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.le_of_mul_self_le_mul_self

/-- info: 'TDLean.Core.NatLogSqrt.pow_pos'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_pos'

/-- info: 'TDLean.Core.NatLogSqrt.pow_le_pow_right'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_le_pow_right'

/-- info: 'TDLean.Core.NatLogSqrt.pow_lt_pow_succ'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_lt_pow_succ'

/-- info: 'TDLean.Core.NatLogSqrt.pow_lt_pow_right'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_lt_pow_right'

/-- info: 'TDLean.Core.NatLogSqrt.pow_le_pow_iff_right'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_le_pow_iff_right'

/-- info: 'TDLean.Core.NatLogSqrt.pow_lt_pow_iff_right'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_lt_pow_iff_right'

/-- info: 'TDLean.Core.NatLogSqrt.lt_pow_self'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_pow_self'

/-- info: 'TDLean.Core.NatLogSqrt.am_gm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.am_gm

/-- info: 'TDLean.Core.NatLogSqrt.iter_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.iter_sq_le

/-- info: 'TDLean.Core.NatLogSqrt.lt_iter_succ_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_iter_succ_sq

/-- info: 'TDLean.Core.NatLogSqrt.lt_init_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_init_sq

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_le

/-- info: 'TDLean.Core.NatLogSqrt.lt_succ_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_succ_sqrt

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_le'

/-- info: 'TDLean.Core.NatLogSqrt.lt_succ_sqrt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_succ_sqrt'

/-- info: 'TDLean.Core.NatLogSqrt.le_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.le_sqrt

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_lt

/-- info: 'TDLean.Core.NatLogSqrt.eq_sqrt_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.eq_sqrt_of

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_eq_iff

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_eq

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_eq'

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_le_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_le_sqrt

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_le_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_le_self

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_zero

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_one

/-- info: 'TDLean.Core.NatLogSqrt.log_of_left_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_of_left_le_one

/-- info: 'TDLean.Core.NatLogSqrt.log_eq_go' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_eq_go

/-- info: 'TDLean.Core.NatLogSqrt.go_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.go_spec

/-- info: 'TDLean.Core.NatLogSqrt.pow_log_le_and_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_log_le_and_lt

/-- info: 'TDLean.Core.NatLogSqrt.pow_log_le_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_log_le_self

/-- info: 'TDLean.Core.NatLogSqrt.lt_pow_succ_log_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.lt_pow_succ_log_self

/-- info: 'TDLean.Core.NatLogSqrt.log_eq_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_eq_of

/-- info: 'TDLean.Core.NatLogSqrt.log_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_eq_iff

/-- info: 'TDLean.Core.NatLogSqrt.log_zero_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_zero_right

/-- info: 'TDLean.Core.NatLogSqrt.log_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_of_lt

/-- info: 'TDLean.Core.NatLogSqrt.log_one_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_one_right

/-- info: 'TDLean.Core.NatLogSqrt.log_of_one_lt_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_of_one_lt_of_le

/-- info: 'TDLean.Core.NatLogSqrt.log_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_pow

/-- info: 'TDLean.Core.NatLogSqrt.pow_le_iff_le_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.pow_le_iff_le_log

/-- info: 'TDLean.Core.NatLogSqrt.log_lt_iff_lt_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_lt_iff_lt_pow

/-- info: 'TDLean.Core.NatLogSqrt.log_mono_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_mono_right

/-- info: 'TDLean.Core.NatLogSqrt.sqrt_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.sqrt_values

/-- info: 'TDLean.Core.NatLogSqrt.log_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.NatLogSqrt.log_values

