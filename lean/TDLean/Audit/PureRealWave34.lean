/-
  TDLean.Audit.PureRealWave34 -- axiom guards for: F7: zeta_E does not depend on the cut and is the Dirichlet series on Re s >= 2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.EMShift

/-! ### F7: zeta_E does not depend on the cut and is the Dirichlet series on Re s >= 2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CauchySeq.lim_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CauchySeq.lim_shift

/-- info: 'TDLean.PureReal.C.headL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.headL

/-- info: 'TDLean.PureReal.C.headR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.headR

/-- info: 'TDLean.PureReal.C.corr_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.corr_step

/-- info: 'TDLean.PureReal.C.headE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.headE

/-- info: 'TDLean.PureReal.C.head_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.head_step

/-- info: 'TDLean.PureReal.C.idx_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.idx_succ

/-- info: 'TDLean.PureReal.C.esum_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_shift

/-- info: 'TDLean.PureReal.C.tail_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tail_step

/-- info: 'TDLean.PureReal.C.hN_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hN_succ

/-- info: 'TDLean.PureReal.C.zetaE_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_step

/-- info: 'TDLean.PureReal.C.hN_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hN_add

/-- info: 'TDLean.PureReal.C.zetaE_cut' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_cut

/-- info: 'TDLean.PureReal.C.R.eqv_of_approx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.eqv_of_approx

/-- info: 'TDLean.PureReal.C.exp_le_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_le_inv

/-- info: 'TDLean.PureReal.C.one_le_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_re

/-- info: 'TDLean.PureReal.C.n1_corr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_corr

/-- info: 'TDLean.PureReal.C.agree_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.agree_q

/-- info: 'TDLean.PureReal.C.R.abs_tri3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.abs_tri3

/-- info: 'TDLean.PureReal.C.R.ofQ_add3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.ofQ_add3

/-- info: 'TDLean.PureReal.C.zetaE_eq_zeta2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_eq_zeta2
