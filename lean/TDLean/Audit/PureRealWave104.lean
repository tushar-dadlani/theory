/-
  TDLean.Audit.PureRealWave104 -- axiom guards for: H64: CFejerPrep.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CFejerPrep

/-! ### H64: CFejerPrep

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.integral_abs_le_int' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_abs_le_int

/-- info: 'TDLean.PureReal.Q.clampAB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampAB

/-- info: 'TDLean.PureReal.Q.clampAB_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampAB_ge

/-- info: 'TDLean.PureReal.Q.clampAB_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampAB_le

/-- info: 'TDLean.PureReal.Q.clampAB_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampAB_close

/-- info: 'TDLean.PureReal.Q.abs_sub_commP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_sub_commP

/-- info: 'TDLean.PureReal.R.nearAB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.nearAB

/-- info: 'TDLean.PureReal.R.abs_le_two_ab' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_two_ab

/-- info: 'TDLean.PureReal.qhalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qhalf

/-- info: 'TDLean.PureReal.qthird' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qthird

/-- info: 'TDLean.PureReal.R.one_mulR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_mulR

/-- info: 'TDLean.PureReal.near3_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.near3_eqv

/-- info: 'TDLean.PureReal.R.sin_ge_half_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_half_real

/-- info: 'TDLean.PureReal.R.sin_ge_third_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_third_real

/-- info: 'TDLean.PureReal.R.le_of_sub_nonpos'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_sub_nonpos'

/-- info: 'TDLean.PureReal.R.ge_of_sub_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ge_of_sub_nonneg'

/-- info: 'TDLean.PureReal.R.sin_pi_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_pi_sub

/-- info: 'TDLean.PureReal.R.sin_ge_mid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_mid
