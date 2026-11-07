/-
  TDLean.Audit.PureRealWave97 -- axiom guards for: H57: CArctan.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CArctan

/-! ### H57: CArctan

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.invC_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.invC_mul

/-- info: 'TDLean.PureReal.R.clampLo_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampLo_ge

/-- info: 'TDLean.PureReal.R.invC_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.invC_nonneg

/-- info: 'TDLean.PureReal.R.invC_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.invC_bound

/-- info: 'TDLean.PureReal.R.invC_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.invC_lip

/-- info: 'TDLean.PureReal.R.atanF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF

/-- info: 'TDLean.PureReal.Q.mul_self_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_self_nonneg

/-- info: 'TDLean.PureReal.R.mul_self_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_self_nonneg

/-- info: 'TDLean.PureReal.R.one_le_one_add_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_one_add_sq

/-- info: 'TDLean.PureReal.R.one_add_sq_mul_atanF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_add_sq_mul_atanF

/-- info: 'TDLean.PureReal.R.sub_self_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sub_self_eqv

/-- info: 'TDLean.PureReal.R.atanF_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_lip

/-- info: 'TDLean.PureReal.R.atanF_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_respects

/-- info: 'TDLean.PureReal.R.atanF_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_bound

/-- info: 'TDLean.PureReal.R.atanF_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_nonneg

/-- info: 'TDLean.PureReal.atanω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.atanω

/-- info: 'TDLean.PureReal.R.atanF_ucOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_ucOn

/-- info: 'TDLean.PureReal.R.atanK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanK

/-- info: 'TDLean.PureReal.R.atanK_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanK_respects

/-- info: 'TDLean.PureReal.R.atanK_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanK_zero

/-- info: 'TDLean.PureReal.R.atanK_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanK_hasDeriv

/-- info: 'TDLean.PureReal.R.abs_zero_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_zero_le

/-- info: 'TDLean.PureReal.R.atanK_indep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanK_indep

/-- info: 'TDLean.PureReal.atanBase' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.atanBase

/-- info: 'TDLean.PureReal.R.arctan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan

/-- info: 'TDLean.PureReal.R.abs_le_bound1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_bound1

/-- info: 'TDLean.PureReal.nat_two_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_two_le

/-- info: 'TDLean.PureReal.R.arctan_eqv_atanK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_eqv_atanK

/-- info: 'TDLean.PureReal.R.HasDerivOnR.congrFL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.congrFL

/-- info: 'TDLean.PureReal.R.arctan_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_hasDeriv

/-- info: 'TDLean.PureReal.R.arctan_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_zero

/-- info: 'TDLean.PureReal.R.arctan_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_respects

/-- info: 'TDLean.PureReal.R.abs_arctan_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_arctan_le

/-- info: 'TDLean.PureReal.R.abs_arctan_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_arctan_mq

/-- info: 'TDLean.PureReal.R.abs_one_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_one_qn

/-- info: 'TDLean.PureReal.R.abs_sin_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sin_qn

/-- info: 'TDLean.PureReal.R.abs_cos_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_cos_qn

/-- info: 'TDLean.PureReal.R.atanF_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_hasDeriv

/-- info: 'TDLean.PureReal.R.atanG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG

/-- info: 'TDLean.PureReal.R.atanG_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG_respects

/-- info: 'TDLean.PureReal.R.atanG_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG_zero

/-- info: 'TDLean.PureReal.R.atanG_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG_bound

/-- info: 'TDLean.PureReal.R.atanG'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG'

/-- info: 'TDLean.PureReal.R.atanG'_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG'_bound

/-- info: 'TDLean.PureReal.R.atanG_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanG_hasDeriv

/-- info: 'TDLean.PureReal.R.atanW_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanW_alg

/-- info: 'TDLean.PureReal.R.atanW_deriv_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanW_deriv_zero

/-- info: 'TDLean.PureReal.R.sin_arctan_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_arctan_on

/-- info: 'TDLean.PureReal.R.sin_arctan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_arctan

/-- info: 'TDLean.PureReal.R.PosBound.nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.nonneg

/-- info: 'TDLean.PureReal.R.PosBound.ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.ge

/-- info: 'TDLean.PureReal.R.nonneg_of_mul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.nonneg_of_mul_pos

/-- info: 'TDLean.PureReal.R.ge_of_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ge_of_sq

/-- info: 'TDLean.PureReal.R.eqv_of_sq_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_of_sq_eqv

/-- info: 'TDLean.PureReal.perN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.perN

/-- info: 'TDLean.PureReal.R.persist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.persist

/-- info: 'TDLean.PureReal.R.cos_arctan_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_arctan_sq

/-- info: 'TDLean.PureReal.R.cos_arctan_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_arctan_hasDeriv

/-- info: 'TDLean.PureReal.R.cos_arctan_sq_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_arctan_sq_ge

/-- info: 'TDLean.PureReal.R.cos_arctan_ge_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_arctan_ge_on

/-- info: 'TDLean.PureReal.R.cos_arctan_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_arctan_ge

/-- info: 'TDLean.PureReal.R.atanF_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.atanF_neg

/-- info: 'TDLean.PureReal.R.arctan_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_neg

/-- info: 'TDLean.PureReal.one_le_Cbd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.one_le_Cbd

/-- info: 'TDLean.PureReal.R.abs_sin_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sin_le

/-- info: 'TDLean.PureReal.R.abs_cos_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_cos_le

/-- info: 'TDLean.PureReal.R.abs_mul_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_mq

/-- info: 'TDLean.PureReal.R.arctan_one_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_one_le
