/-
  TDLean.Audit.PureRealWave96 -- axiom guards for: H56: CFTCReal.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CFTCReal

/-! ### H56: CFTCReal

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.neg_qn_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_qn_le

/-- info: 'TDLean.PureReal.Q.clampK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampK

/-- info: 'TDLean.PureReal.Q.abs_clampK_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_clampK_sub

/-- info: 'TDLean.PureReal.R.clampK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampK

/-- info: 'TDLean.PureReal.Q.clampK_bounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampK_bounds

/-- info: 'TDLean.PureReal.Q.abs_le_of_bounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_le_of_bounds

/-- info: 'TDLean.PureReal.Q.abs_clampK_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_clampK_le

/-- info: 'TDLean.PureReal.Q.lt_neg_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_neg_succ

/-- info: 'TDLean.PureReal.Q.lt_clampK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_clampK

/-- info: 'TDLean.PureReal.Q.neg_le_of_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_le_of_abs_le

/-- info: 'TDLean.PureReal.Q.clampK_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.clampK_eqv

/-- info: 'TDLean.PureReal.total_eqvB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.total_eqvB

/-- info: 'TDLean.PureReal.R.integral_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_abs_le

/-- info: 'TDLean.PureReal.R.Gq_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gq_lip

/-- info: 'TDLean.PureReal.abs_base_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_base_le

/-- info: 'TDLean.PureReal.abs_clamp_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_clamp_le'

/-- info: 'TDLean.PureReal.R.Gq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gq

/-- info: 'TDLean.PureReal.gψ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.gψ

/-- info: 'TDLean.PureReal.R.Gq_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gq_close

/-- info: 'TDLean.PureReal.gψ_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.gψ_mono

/-- info: 'TDLean.PureReal.gψ_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.gψ_err

/-- info: 'TDLean.PureReal.R.GrSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.GrSeq

/-- info: 'TDLean.PureReal.R.Gr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gr

/-- info: 'TDLean.PureReal.R.Gr_approx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gr_approx

/-- info: 'TDLean.PureReal.R.eqv_of_abs_sub_le_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_of_abs_sub_le_zero

/-- info: 'TDLean.PureReal.R.Gr_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gr_respects

/-- info: 'TDLean.PureReal.four_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.four_im

/-- info: 'TDLean.PureReal.R.abs_sub_reading' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sub_reading

/-- info: 'TDLean.PureReal.Q.abs5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs5

/-- info: 'TDLean.PureReal.ftcR_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ftcR_const

/-- info: 'TDLean.PureReal.nat_aux1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_aux1

/-- info: 'TDLean.PureReal.R.ftcR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ftcR

/-- info: 'TDLean.PureReal.R.Gr_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Gr_ofQ

/-- info: 'TDLean.PureReal.R.HasDerivOnR.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.comp
