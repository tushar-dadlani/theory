/-
  TDLean.Audit.PureRealWave20 -- axiom guards for: D2b, the zero of cos in [1, 2].

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Pi

/-! ### D2b, the zero of cos in [1, 2]

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.le_of_ofQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_ofQ_le

/-- info: 'TDLean.PureReal.R.swap_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.swap_sub

/-- info: 'TDLean.PureReal.Q.neg_le_neg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_le_neg'

/-- info: 'TDLean.PureReal.R.neg_le_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg_le_neg

/-- info: 'TDLean.PureReal.Q.neg_nonpos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_nonpos

/-- info: 'TDLean.PureReal.PiT.w' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w

/-- info: 'TDLean.PureReal.PiT.w_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_pos

/-- info: 'TDLean.PureReal.PiT.w_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_nonneg

/-- info: 'TDLean.PureReal.PiT.w_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_le_one

/-- info: 'TDLean.PureReal.PiT.w_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_lower

/-- info: 'TDLean.PureReal.PiT.K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.K

/-- info: 'TDLean.PureReal.PiT.e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.e

/-- info: 'TDLean.PureReal.PiT.e_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.e_nonneg

/-- info: 'TDLean.PureReal.PiT.K_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.K_ge

/-- info: 'TDLean.PureReal.PiT.e_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.e_le

/-- info: 'TDLean.PureReal.PiT.a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.a

/-- info: 'TDLean.PureReal.PiT.w_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_succ

/-- info: 'TDLean.PureReal.PiT.Inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.Inv

/-- info: 'TDLean.PureReal.PiT.abs2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.abs2

/-- info: 'TDLean.PureReal.PiT.cos_one_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.cos_one_nonneg

/-- info: 'TDLean.PureReal.PiT.cos_two_nonpos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.cos_two_nonpos

/-- info: 'TDLean.PureReal.PiT.inv_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.inv_zero

/-- info: 'TDLean.PureReal.PiT.inv_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.inv_succ

/-- info: 'TDLean.PureReal.PiT.inv_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.inv_all

/-- info: 'TDLean.PureReal.PiT.q23' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.q23

/-- info: 'TDLean.PureReal.PiT.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.step

/-- info: 'TDLean.PureReal.PiT.nest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.nest

/-- info: 'TDLean.PureReal.PiT.nest_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.nest_hi

/-- info: 'TDLean.PureReal.PiT.close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.close

/-- info: 'TDLean.PureReal.PiT.w_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_two

/-- info: 'TDLean.PureReal.PiT.w_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_pow

/-- info: 'TDLean.PureReal.PiT.kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.kk

/-- info: 'TDLean.PureReal.PiT.w_kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.w_kk

/-- info: 'TDLean.PureReal.PiT.kk_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.kk_mono

/-- info: 'TDLean.PureReal.PiT.reg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.reg

/-- info: 'TDLean.PureReal.PiT.z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.z

/-- info: 'TDLean.PureReal.PiT.le_kk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.le_kk

/-- info: 'TDLean.PureReal.PiT.near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.near

/-- info: 'TDLean.PureReal.PiT.a_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.a_in

/-- info: 'TDLean.PureReal.PiT.z_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.z_in

/-- info: 'TDLean.PureReal.PiT.cos_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.cos_lip

/-- info: 'TDLean.PureReal.PiT.cos_z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.cos_z

/-- info: 'TDLean.PureReal.PiT.le_z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.le_z

/-- info: 'TDLean.PureReal.PiT.z_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.z_le
