/-
  TDLean.Audit.PureRealWave32 -- axiom guards for: F5: the size of the Euler-Maclaurin term.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.EMBound

/-! ### F5: the size of the Euler-Maclaurin term

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.abs_inv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_inv_le

/-- info: 'TDLean.PureReal.C.n1_add_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_add_le_of

/-- info: 'TDLean.PureReal.C.n1_neg_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_neg_le_of

/-- info: 'TDLean.PureReal.C.n1_le_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_le_mono

/-- info: 'TDLean.PureReal.C.n1_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_zero

/-- info: 'TDLean.PureReal.C.nn_of_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.nn_of_n1

/-- info: 'TDLean.PureReal.C.n1_inv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_inv_le

/-- info: 'TDLean.PureReal.C.n1_inv_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_inv_le_of

/-- info: 'TDLean.PureReal.C.n1_sm1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_sm1

/-- info: 'TDLean.PureReal.C.n1_sp1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_sp1

/-- info: 'TDLean.PureReal.C.n1_emA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_emA

/-- info: 'TDLean.PureReal.C.n1_emB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_emB

/-- info: 'TDLean.PureReal.C.cB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cB

/-- info: 'TDLean.PureReal.C.aB_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aB_nn

/-- info: 'TDLean.PureReal.C.bB_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bB_nn

/-- info: 'TDLean.PureReal.C.le_cB_A' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_cB_A

/-- info: 'TDLean.PureReal.C.le_cB_B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_cB_B

/-- info: 'TDLean.PureReal.C.n1_ec0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec0

/-- info: 'TDLean.PureReal.C.n1_ec1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec1

/-- info: 'TDLean.PureReal.C.n1_ec2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec2

/-- info: 'TDLean.PureReal.C.n1_ec3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec3

/-- info: 'TDLean.PureReal.C.n1_ec4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec4

/-- info: 'TDLean.PureReal.C.n1_ec5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ec5

/-- info: 'TDLean.PureReal.C.two_le_S2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_le_S2

/-- info: 'TDLean.PureReal.C.n1_bt1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bt1

/-- info: 'TDLean.PureReal.C.n1_bt2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bt2

/-- info: 'TDLean.PureReal.C.n1_bt3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bt3

/-- info: 'TDLean.PureReal.C.n1_bt4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bt4

/-- info: 'TDLean.PureReal.C.n1_bt5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bt5

/-- info: 'TDLean.PureReal.C.Q.neg_nonpos_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Q.neg_nonpos_of

/-- info: 'TDLean.PureReal.C.n1_bL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_bL

/-- info: 'TDLean.PureReal.C.n1_rem1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_rem1

/-- info: 'TDLean.PureReal.C.n1_emRem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_emRem

/-- info: 'TDLean.PureReal.C.T5B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.T5B

/-- info: 'TDLean.PureReal.C.n1_T5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_T5

/-- info: 'TDLean.PureReal.C.invL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.invL

/-- info: 'TDLean.PureReal.C.invR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.invR

/-- info: 'TDLean.PureReal.C.alg_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.alg_inv

/-- info: 'TDLean.PureReal.C.n1_zt_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_zt_le

/-- info: 'TDLean.PureReal.C.exp_le_one_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_le_one_of

/-- info: 'TDLean.PureReal.C.n1_emterm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_emterm

/-- info: 'TDLean.PureReal.C.tm4_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm4_eqv

/-- info: 'TDLean.PureReal.C.h4_le_h2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.h4_le_h2

/-- info: 'TDLean.PureReal.C.Kd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Kd

/-- info: 'TDLean.PureReal.C.emterm_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_sq
