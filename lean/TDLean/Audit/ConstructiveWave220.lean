/-
  TDLean.Audit.ConstructiveWave220 -- axiom guards for: Constructive ladder --
  Borel-Caratheodory coefficient bound by finite sums

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBorelCoef

/-- info: 'TDLean.Constructive.Cx.bc_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_re

/-- info: 'TDLean.Constructive.Cx.bc_fE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_fE

/-- info: 'TDLean.Constructive.Cx.bc_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_X

/-- info: 'TDLean.Constructive.Cx.bc_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_assoc

/-- info: 'TDLean.Constructive.Cx.bc_assoc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_assoc2

/-- info: 'TDLean.Constructive.Cx.bc_conjc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_conjc

/-- info: 'TDLean.Constructive.Cx.bc_conj0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_conj0

/-- info: 'TDLean.Constructive.Cx.bc_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_h0

/-- info: 'TDLean.Constructive.Cx.bc_h1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_h1

/-- info: 'TDLean.Constructive.Cx.bc_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_lin

/-- info: 'TDLean.Constructive.Cx.bc_neg0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_neg0

/-- info: 'TDLean.Constructive.Cx.bc_add2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_add2

/-- info: 'TDLean.Constructive.Cx.bc_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_m1

/-- info: 'TDLean.Constructive.Cx.bc_negadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_negadd

/-- info: 'TDLean.Constructive.Cx.bc_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sub

/-- info: 'TDLean.Constructive.Cx.bc_fin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_fin_re

/-- info: 'TDLean.Constructive.Cx.cj_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_respects

/-- info: 'TDLean.Constructive.Cx.bc_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_term

/-- info: 'TDLean.Constructive.Cx.esum_single1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_single1

/-- info: 'TDLean.Constructive.Cx.esum_negC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_negC

/-- info: 'TDLean.Constructive.Cx.esum_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_lin

/-- info: 'TDLean.Constructive.Cx.esum_subC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_subC

/-- info: 'TDLean.Constructive.Cx.esum_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_re_nonneg

/-- info: 'TDLean.Constructive.Cx.nd_lemma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nd_lemma

/-- info: 'TDLean.Constructive.Cx.nd_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nd_conj

/-- info: 'TDLean.Constructive.Cx.bcG_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bcG_expand

/-- info: 'TDLean.Constructive.Cx.bc_sum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sum_swap

/-- info: 'TDLean.Constructive.Cx.bcc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bcc_zero

/-- info: 'TDLean.Constructive.Cx.bc_sumG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumG

/-- info: 'TDLean.Constructive.Cx.bc_sumE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumE

/-- info: 'TDLean.Constructive.Cx.bc_sumGE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumGE

/-- info: 'TDLean.Constructive.Cx.bc_sumcGE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumcGE

/-- info: 'TDLean.Constructive.Cx.bc_sumf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumf

/-- info: 'TDLean.Constructive.Cx.bc_sumfE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_sumfE

/-- info: 'TDLean.Constructive.Cx.nonneg_of_mq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nonneg_of_mq_mul

/-- info: 'TDLean.Constructive.Cx.bc_dir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_dir

/-- info: 'TDLean.Constructive.Cx.two_half_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_half_le

/-- info: 'TDLean.Constructive.Cx.bc_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_coef
