/-
  TDLean.Audit.PureRealWave46 -- axiom guards for: H8: complex derivatives and exp' = exp.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CHolo

/-! ### H8: complex derivatives and exp' = exp

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.HasDerivOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn

/-- info: 'TDLean.PureReal.C.n1_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_zero_eqv

/-- info: 'TDLean.PureReal.C.rem_zero_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem_zero_le

/-- info: 'TDLean.PureReal.C.n1_small_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_small_mono

/-- info: 'TDLean.PureReal.C.HasDerivOn.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.congr

/-- info: 'TDLean.PureReal.C.remConstL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remConstL

/-- info: 'TDLean.PureReal.C.HasDerivOn.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.const

/-- info: 'TDLean.PureReal.C.remIdL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remIdL

/-- info: 'TDLean.PureReal.C.HasDerivOn.id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.id

/-- info: 'TDLean.PureReal.C.remAddL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remAddL

/-- info: 'TDLean.PureReal.C.remAddR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remAddR

/-- info: 'TDLean.PureReal.C.rem_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem_add

/-- info: 'TDLean.PureReal.C.HasDerivOn.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.add

/-- info: 'TDLean.PureReal.C.remCmulL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remCmulL

/-- info: 'TDLean.PureReal.C.remCmulR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remCmulR

/-- info: 'TDLean.PureReal.C.rem_const_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem_const_mul

/-- info: 'TDLean.PureReal.C.scale_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.scale_err

/-- info: 'TDLean.PureReal.C.HasDerivOn.const_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.const_mul

/-- info: 'TDLean.PureReal.C.at0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.at0

/-- info: 'TDLean.PureReal.C.ωe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ωe

/-- info: 'TDLean.PureReal.C.neg_zero_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_zero_q

/-- info: 'TDLean.PureReal.C.cexp_re_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_re_alg

/-- info: 'TDLean.PureReal.C.cexp_im_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_im_alg

/-- info: 'TDLean.PureReal.C.cexp_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_small

/-- info: 'TDLean.PureReal.C.cxB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxB

/-- info: 'TDLean.PureReal.C.n1_cexp_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_cexp_le

/-- info: 'TDLean.PureReal.C.expRemL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.expRemL

/-- info: 'TDLean.PureReal.C.expRemR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.expRemR

/-- info: 'TDLean.PureReal.C.exp_rem_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_rem_alg

/-- info: 'TDLean.PureReal.C.cexp_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_hasDeriv

/-- info: 'TDLean.PureReal.C.R.mul_le_mul_right_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.mul_le_mul_right_ofQ

/-- info: 'TDLean.PureReal.C.prodL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prodL

/-- info: 'TDLean.PureReal.C.prodR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prodR

/-- info: 'TDLean.PureReal.C.prod_rem_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prod_rem_eqv

/-- info: 'TDLean.PureReal.C.diffR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.diffR

/-- info: 'TDLean.PureReal.C.diff_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.diff_eqv

/-- info: 'TDLean.PureReal.C.chainL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.chainL

/-- info: 'TDLean.PureReal.C.chainR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.chainR

/-- info: 'TDLean.PureReal.C.chain_rem_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.chain_rem_eqv

/-- info: 'TDLean.PureReal.C.shift_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shift_eqv

/-- info: 'TDLean.PureReal.C.mul_comm'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_comm'

/-- info: 'TDLean.PureReal.C.HasDerivOn.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.mul

/-- info: 'TDLean.PureReal.C.comp_K_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.comp_K_le

/-- info: 'TDLean.PureReal.C.HasDerivOn.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivOn.comp

/-- info: 'TDLean.PureReal.C.n1_ofR_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_ofR_one

/-- info: 'TDLean.PureReal.C.exp_mul_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_mul_hasDeriv
