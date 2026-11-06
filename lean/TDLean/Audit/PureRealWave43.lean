/-
  TDLean.Audit.PureRealWave43 -- axiom guards for: H5: maxima, minima and clamps.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Clamp

/-! ### H5: maxima, minima and clamps

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.max

/-- info: 'TDLean.PureReal.Q.min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.min

/-- info: 'TDLean.PureReal.Q.le_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_total

/-- info: 'TDLean.PureReal.Q.le_of_not_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_not_le

/-- info: 'TDLean.PureReal.Q.le_max_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_max_left

/-- info: 'TDLean.PureReal.Q.le_max_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_max_right

/-- info: 'TDLean.PureReal.Q.min_le_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.min_le_left

/-- info: 'TDLean.PureReal.Q.min_le_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.min_le_right

/-- info: 'TDLean.PureReal.Q.max_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.max_le

/-- info: 'TDLean.PureReal.Q.le_min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_min

/-- info: 'TDLean.PureReal.Q.le_add_abs_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_abs_sub

/-- info: 'TDLean.PureReal.Q.abs_max_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_max_sub_le

/-- info: 'TDLean.PureReal.Q.abs_min_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_min_sub_le

/-- info: 'TDLean.PureReal.Q.two_inv_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.two_inv_nonneg

/-- info: 'TDLean.PureReal.R.clampLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampLo

/-- info: 'TDLean.PureReal.R.clampHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampHi

/-- info: 'TDLean.PureReal.R.clamp_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clamp_eqv

/-- info: 'TDLean.PureReal.R.clampHi_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampHi_eqv

/-- info: 'TDLean.PureReal.R.clampLo_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampLo_respects

/-- info: 'TDLean.PureReal.R.clampHi_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampHi_respects

/-- info: 'TDLean.PureReal.R.clampLo_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampLo_lip

/-- info: 'TDLean.PureReal.R.clampHi_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampHi_lip

/-- info: 'TDLean.PureReal.R.clampQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ

/-- info: 'TDLean.PureReal.R.clampQ_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ_lo

/-- info: 'TDLean.PureReal.R.clampQ_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ_hi

/-- info: 'TDLean.PureReal.R.clampQ_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ_eqv

/-- info: 'TDLean.PureReal.R.clampQ_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ_respects

/-- info: 'TDLean.PureReal.R.clampQ_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampQ_lip
