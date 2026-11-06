/-
  TDLean.Audit.PureRealWave86 -- axiom guards for: H46: CDirMul.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CDirMul

/-! ### H46: CDirMul

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.rpow_mono_n' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_mono_n

/-- info: 'TDLean.PureReal.R.rpow_mul_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_mul_nat

/-- info: 'TDLean.PureReal.R.rpow_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_split

/-- info: 'TDLean.PureReal.R.one_add_inv_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_add_inv_nonneg

/-- info: 'TDLean.PureReal.R.rpow_sum_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_sum_le

/-- info: 'TDLean.PureReal.R.rpow_sum_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_sum_le'

/-- info: 'TDLean.PureReal.R.fsum_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum_le

/-- info: 'TDLean.PureReal.R.fsum_prod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum_prod

/-- info: 'TDLean.PureReal.nat_hyp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_hyp

/-- info: 'TDLean.PureReal.nat_hyp_big_e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_hyp_big_e

/-- info: 'TDLean.PureReal.nat_hyp_big_d' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_hyp_big_d

/-- info: 'TDLean.PureReal.C.rd_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rd_algL

/-- info: 'TDLean.PureReal.C.rd_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rd_algR

/-- info: 'TDLean.PureReal.C.rd_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rd_alg

/-- info: 'TDLean.PureReal.C.addsub_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub_algL

/-- info: 'TDLean.PureReal.C.addsub_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub_algR

/-- info: 'TDLean.PureReal.C.addsub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub_alg

/-- info: 'TDLean.PureReal.C.lim3_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lim3_algL

/-- info: 'TDLean.PureReal.C.lim3_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lim3_algR

/-- info: 'TDLean.PureReal.C.lim3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lim3_alg

/-- info: 'TDLean.PureReal.C.esum_plus' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_plus

/-- info: 'TDLean.PureReal.C.esum_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_zero

/-- info: 'TDLean.PureReal.C.esum_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_tail

/-- info: 'TDLean.PureReal.C.esum_tail'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_tail'

/-- info: 'TDLean.PureReal.C.esum_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_single

/-- info: 'TDLean.PureReal.C.esum_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_swap

/-- info: 'TDLean.PureReal.C.esum_prod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_prod

/-- info: 'TDLean.PureReal.C.esum_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_n1_le

/-- info: 'TDLean.PureReal.C.cond_dpos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cond_dpos

/-- info: 'TDLean.PureReal.C.cond_dneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cond_dneg

/-- info: 'TDLean.PureReal.C.dconv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv

/-- info: 'TDLean.PureReal.C.cond_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cond_split

/-- info: 'TDLean.PureReal.C.rect_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rect_split

/-- info: 'TDLean.PureReal.C.hyp_term_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hyp_term_zero

/-- info: 'TDLean.PureReal.C.dconv_extend' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv_extend

/-- info: 'TDLean.PureReal.C.hyp_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hyp_single

/-- info: 'TDLean.PureReal.C.tri_collapse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tri_collapse

/-- info: 'TDLean.PureReal.C.out_term' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.out_term

/-- info: 'TDLean.PureReal.C.out_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.out_bound

/-- info: 'TDLean.PureReal.C.dmul_finite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dmul_finite

/-- info: 'TDLean.PureReal.C.dmul_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dmul_bound

/-- info: 'TDLean.PureReal.C.dmul_lim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dmul_lim
