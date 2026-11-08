/-
  TDLean.Audit.PureRealWave223 -- axiom guards for: PureReal H183 (CArctanInv308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CArctanInv308

/-! ### PureReal H183 (CArctanInv308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.clampK_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampK_close

/-- info: 'TDLean.PureReal.Q.neg_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_swap

/-- info: 'TDLean.PureReal.R.nearK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.nearK

/-- info: 'TDLean.PureReal.R.sin_ofQ_ge_third_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ofQ_ge_third_mul

/-- info: 'TDLean.PureReal.Q.nonneg_neg_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.nonneg_neg_of_le

/-- info: 'TDLean.PureReal.R.abs_sin_ofQ_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sin_ofQ_ge

/-- info: 'TDLean.PureReal.R.eqv_zero_of_sin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_zero_of_sin

/-- info: 'TDLean.PureReal.R.sin_cos_ofQ_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_cos_ofQ_half

/-- info: 'TDLean.PureReal.R.eqv_zero_of_sin_cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_zero_of_sin_cos

/-- info: 'TDLean.PureReal.R.tan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tan

/-- info: 'TDLean.PureReal.R.tan_mul_cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tan_mul_cos

/-- info: 'TDLean.PureReal.R.sin_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_sub

/-- info: 'TDLean.PureReal.R.cos_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_sub

/-- info: 'TDLean.PureReal.R.arctan_tan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_tan
