/-
  TDLean.Audit.PureRealWave28 -- axiom guards for: F1: derivatives of complex-valued functions of a real variable.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CDeriv

/-! ### F1: derivatives of complex-valued functions of a real variable

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.zero_le_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.zero_le_qn

/-- info: 'TDLean.PureReal.R.abs_zero_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_zero_qn

/-- info: 'TDLean.PureReal.R.one_mul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_mul_le

/-- info: 'TDLean.PureReal.R.abs_mul_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_qn

/-- info: 'TDLean.PureReal.R.abs_add_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_add_qn

/-- info: 'TDLean.PureReal.R.abs_neg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_neg_le

/-- info: 'TDLean.PureReal.R.HasDerivOnR.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.neg

/-- info: 'TDLean.PureReal.R.HasDerivOnR.cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.cmul

/-- info: 'TDLean.PureReal.R.HasDerivOnR.congrF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.congrF

/-- info: 'TDLean.PureReal.R.HasDerivOnR.scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.scale

/-- info: 'TDLean.PureReal.R.HasDerivOnR.id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.id

/-- info: 'TDLean.PureReal.R.pw_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw_respects

/-- info: 'TDLean.PureReal.R.pw_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw_abs

/-- info: 'TDLean.PureReal.nat_one_le_pow2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_one_le_pow2

/-- info: 'TDLean.PureReal.nat_pw_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_pw_bound

/-- info: 'TDLean.PureReal.R.pw_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pw_deriv

/-- info: 'TDLean.PureReal.C.n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1

/-- info: 'TDLean.PureReal.C.n1_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_respects

/-- info: 'TDLean.PureReal.C.re_le_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_le_n1

/-- info: 'TDLean.PureReal.C.im_le_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.im_le_n1

/-- info: 'TDLean.PureReal.C.n1_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_nonneg

/-- info: 'TDLean.PureReal.C.Q.n1_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Q.n1_add

/-- info: 'TDLean.PureReal.C.n1_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_add_le

/-- info: 'TDLean.PureReal.C.Q.n1_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Q.n1_mul

/-- info: 'TDLean.PureReal.C.n1_mul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_mul_le

/-- info: 'TDLean.PureReal.C.n1_mul_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_mul_le_of

/-- info: 'TDLean.PureReal.C.DerivB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB

/-- info: 'TDLean.PureReal.C.DerivB.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.weaken

/-- info: 'TDLean.PureReal.C.DerivB.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.congr

/-- info: 'TDLean.PureReal.C.DerivB.congrF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.congrF

/-- info: 'TDLean.PureReal.C.DerivB.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.const

/-- info: 'TDLean.PureReal.C.DerivB.ofR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.ofR

/-- info: 'TDLean.PureReal.C.DerivB.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.add

/-- info: 'TDLean.PureReal.C.DerivB.bF'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.bF'

/-- info: 'TDLean.PureReal.C.DerivB.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.mul

/-- info: 'TDLean.PureReal.C.DerivB.mvt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DerivB.mvt
