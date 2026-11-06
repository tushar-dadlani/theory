/-
  TDLean.Audit.PureRealWave39 -- axiom guards for: H1: the fundamental theorem of calculus, the integral as data.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Integral

/-! ### H1: the fundamental theorem of calculus, the integral as data

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.sumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR

/-- info: 'TDLean.PureReal.R.sumR_telescope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_telescope

/-- info: 'TDLean.PureReal.R.abs_sumR_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sumR_le

/-- info: 'TDLean.PureReal.R.sumR_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_le

/-- info: 'TDLean.PureReal.R.ofQ_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ_add

/-- info: 'TDLean.PureReal.R.sumR_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_const

/-- info: 'TDLean.PureReal.R.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.step

/-- info: 'TDLean.PureReal.R.pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pt

/-- info: 'TDLean.PureReal.R.RS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.RS

/-- info: 'TDLean.PureReal.R.IsIntegralOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn

/-- info: 'TDLean.PureReal.pt_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_succ

/-- info: 'TDLean.PureReal.pt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_zero

/-- info: 'TDLean.PureReal.pt_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_top

/-- info: 'TDLean.PureReal.pt_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_le

/-- info: 'TDLean.PureReal.abs_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_step

/-- info: 'TDLean.PureReal.total_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.total_eqv

/-- info: 'TDLean.PureReal.R.ftc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ftc

/-- info: 'TDLean.PureReal.R.eqv_of_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_of_small

/-- info: 'TDLean.PureReal.mesh_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mesh_le

/-- info: 'TDLean.PureReal.R.integral_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_unique

/-- info: 'TDLean.PureReal.R.integral_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_exp
