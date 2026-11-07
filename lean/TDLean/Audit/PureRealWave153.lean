/-
  TDLean.Audit.PureRealWave153 -- axiom guards for: H113: CMidpoint.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMidpoint

/-! ### H113: CMidpoint

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.uci_xm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_xm

/-- info: 'TDLean.PureReal.C.quadG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quadG

/-- info: 'TDLean.PureReal.C.qa_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qa_re

/-- info: 'TDLean.PureReal.C.qa_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qa_im

/-- info: 'TDLean.PureReal.C.quad_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quad_alg

/-- info: 'TDLean.PureReal.C.quadG_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quadG_deriv

/-- info: 'TDLean.PureReal.C.intI_lin_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_lin_zero

/-- info: 'TDLean.PureReal.C.sub2_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sub2_eqv

/-- info: 'TDLean.PureReal.C.zero2_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero2_eqv

/-- info: 'TDLean.PureReal.C.neg0_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg0_eqv

/-- info: 'TDLean.PureReal.C.midpt_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.midpt_algR

/-- info: 'TDLean.PureReal.C.midpt_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.midpt_alg

/-- info: 'TDLean.PureReal.C.mid_finL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mid_finL

/-- info: 'TDLean.PureReal.C.midpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.midpt
