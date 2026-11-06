/-
  TDLean.Audit.PureRealWave56 -- axiom guards for: H18: the core of the Cauchy integral formula.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCauchyCore

/-! ### H18: the core of the Cauchy integral formula

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ofRmmL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofRmmL

/-- info: 'TDLean.PureReal.C.ofRmmR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofRmmR

/-- info: 'TDLean.PureReal.C.ofR_mul_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_mul_mul

/-- info: 'TDLean.PureReal.C.ofR_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_cancel

/-- info: 'TDLean.PureReal.C.tau_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tau_abs

/-- info: 'TDLean.PureReal.C.tau_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tau_succ

/-- info: 'TDLean.PureReal.C.tau_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tau_zero

/-- info: 'TDLean.PureReal.C.tau_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tau_one

/-- info: 'TDLean.PureReal.C.gmin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gmin

/-- info: 'TDLean.PureReal.C.gmin_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gmin_le

/-- info: 'TDLean.PureReal.C.gmin_eq_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gmin_eq_left

/-- info: 'TDLean.PureReal.C.grid_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grid_abs

/-- info: 'TDLean.PureReal.C.grid_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grid_eq

/-- info: 'TDLean.PureReal.C.zmL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zmL

/-- info: 'TDLean.PureReal.C.zero_mul_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_mul_c

/-- info: 'TDLean.PureReal.C.mzL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mzL

/-- info: 'TDLean.PureReal.C.mul_zero_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_zero_c

/-- info: 'TDLean.PureReal.C.azL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.azL

/-- info: 'TDLean.PureReal.C.add_zero_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero_c

/-- info: 'TDLean.PureReal.C.n1_one_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_one_le

/-- info: 'TDLean.PureReal.C.B_zero0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.B_zero0

/-- info: 'TDLean.PureReal.C.segw_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.segw_mem

/-- info: 'TDLean.PureReal.C.n1_ofR_mul_le1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ofR_mul_le1

/-- info: 'TDLean.PureReal.C.H_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.H_hasDeriv

/-- info: 'TDLean.PureReal.C.hBH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hBH

/-- info: 'TDLean.PureReal.C.Hint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Hint

/-- info: 'TDLean.PureReal.C.ucH_ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ucH_ex

/-- info: 'TDLean.PureReal.C.circH_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.circH_zero

/-- info: 'TDLean.PureReal.C.circH_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.circH_eq

/-- info: 'TDLean.PureReal.C.B_zero_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.B_zero_pos

/-- info: 'TDLean.PureReal.C.normW3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normW3

/-- info: 'TDLean.PureReal.C.telescope_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.telescope_le

/-- info: 'TDLean.PureReal.C.Bint_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bint_congr

/-- info: 'TDLean.PureReal.C.A_zero_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.A_zero_pt

/-- info: 'TDLean.PureReal.C.phi_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phi_zero

/-- info: 'TDLean.PureReal.C.A_one_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.A_one_pt

/-- info: 'TDLean.PureReal.C.Aint_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Aint_congr

/-- info: 'TDLean.PureReal.C.cstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cstep

/-- info: 'TDLean.PureReal.C.cstep_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cstep_nonneg

/-- info: 'TDLean.PureReal.C.E_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.E_pt

/-- info: 'TDLean.PureReal.C.A_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.A_step

/-- info: 'TDLean.PureReal.C.cauchy_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cauchy_core
