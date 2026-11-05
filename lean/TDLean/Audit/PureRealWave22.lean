/-
  TDLean.Audit.PureRealWave22 -- axiom guards for: D3, cos and sin enclosed on intervals and after removing periods.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.TrigBox

/-! ### D3, cos and sin enclosed on intervals and after removing periods

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sq_nonneg

/-- info: 'TDLean.PureReal.Q.abs_le_half_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_le_half_sq

/-- info: 'TDLean.PureReal.R.sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sq_nonneg

/-- info: 'TDLean.PureReal.R.abs_le_one_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_one_of

/-- info: 'TDLean.PureReal.R.abs_sin_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sin_le_one

/-- info: 'TDLean.PureReal.R.abs_cos_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_cos_le_one

/-- info: 'TDLean.PureReal.R.cos_lip1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_lip1

/-- info: 'TDLean.PureReal.R.sin_lip1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_lip1

/-- info: 'TDLean.PureReal.R.abs_le_of_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_of_two

/-- info: 'TDLean.PureReal.R.abs_sub_iv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sub_iv

/-- info: 'TDLean.PureReal.abs7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs7

/-- info: 'TDLean.PureReal.R.abs_in7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_in7

/-- info: 'TDLean.PureReal.R.cos_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_box

/-- info: 'TDLean.PureReal.R.sin_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_box

/-- info: 'TDLean.PureReal.tpL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tpL

/-- info: 'TDLean.PureReal.tpU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tpU

/-- info: 'TDLean.PureReal.R.red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.red

/-- info: 'TDLean.PureReal.R.cos_red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_red

/-- info: 'TDLean.PureReal.R.sin_red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_red

/-- info: 'TDLean.PureReal.R.twoPi_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.twoPi_nonneg

/-- info: 'TDLean.PureReal.R.red_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.red_lo

/-- info: 'TDLean.PureReal.R.red_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.red_hi
