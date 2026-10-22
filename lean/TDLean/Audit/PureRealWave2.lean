/-
  TDLean.Audit.PureRealWave2 -- axiom guards for: axiom-free reals, R2: ring normalisers nring, zring, pring and the Rat.lean benchmark
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.NatRing
import TDLean.PureReal.ZRing
import TDLean.PureReal.PRing
import TDLean.PureReal.RingBench

/-! ### R2: ring normalisers nring, zring, pring and the Rat.lean benchmark

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.emono_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.emono_mul

/-- info: 'TDLean.PureReal.emono_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.emono_respects

/-- info: 'TDLean.PureReal.evalP_ins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.evalP_ins

/-- info: 'TDLean.PureReal.evalP_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.evalP_padd

/-- info: 'TDLean.PureReal.evalP_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.evalP_pmul

/-- info: 'TDLean.PureReal.evalP_nf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.evalP_nf

/-- info: 'TDLean.PureReal.vbeq_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.vbeq_eq

/-- info: 'TDLean.PureReal.pbeq_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pbeq_eq

/-- info: 'TDLean.PureReal.nring_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nring_sound

/-- info: 'TDLean.PureReal.test_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.test_comm

/-- info: 'TDLean.PureReal.test_distrib' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.test_distrib

/-- info: 'TDLean.PureReal.test_square' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.test_square

/-- info: 'TDLean.PureReal.test_cross' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.test_cross

/-- info: 'TDLean.PureReal.test_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.test_succ

/-- info: 'TDLean.PureReal.ZE.pp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ZE.pp

/-- info: 'TDLean.PureReal.ZE.nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ZE.nn

/-- info: 'TDLean.PureReal.zEnv_dbl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.zEnv_dbl

/-- info: 'TDLean.PureReal.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.comp

/-- info: 'TDLean.PureReal.zring_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.zring_sound

/-- info: 'TDLean.PureReal.Z.add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_comm

/-- info: 'TDLean.PureReal.Z.add_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_assoc

/-- info: 'TDLean.PureReal.Z.zero_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.zero_add

/-- info: 'TDLean.PureReal.Z.add_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_zero

/-- info: 'TDLean.PureReal.Z.add_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_neg

/-- info: 'TDLean.PureReal.Z.neg_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_neg

/-- info: 'TDLean.PureReal.Z.neg_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_add

/-- info: 'TDLean.PureReal.Z.sub_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.sub_eqv

/-- info: 'TDLean.PureReal.Z.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_comm

/-- info: 'TDLean.PureReal.Z.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_assoc

/-- info: 'TDLean.PureReal.Z.one_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.one_mul

/-- info: 'TDLean.PureReal.Z.mul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_one

/-- info: 'TDLean.PureReal.Z.zero_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.zero_mul

/-- info: 'TDLean.PureReal.Z.mul_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_zero

/-- info: 'TDLean.PureReal.Z.mul_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_add

/-- info: 'TDLean.PureReal.Z.add_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_mul

/-- info: 'TDLean.PureReal.Z.neg_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_mul

/-- info: 'TDLean.PureReal.Z.mul_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_neg

/-- info: 'TDLean.PureReal.Z.neg_mul_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_mul_neg

/-- info: 'TDLean.PureReal.Z.test_diff_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.test_diff_sq

/-- info: 'TDLean.PureReal.Z.test_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.test_four

/-- info: 'TDLean.PureReal.PR.zpow_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.zpow_add

/-- info: 'TDLean.PureReal.PR.zmono_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.zmono_mul

/-- info: 'TDLean.PureReal.PR.zmono_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.zmono_single

/-- info: 'TDLean.PureReal.PR.cn_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.cn_eqv

/-- info: 'TDLean.PureReal.PR.evalP_ins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_ins

/-- info: 'TDLean.PureReal.PR.evalP_insZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_insZ

/-- info: 'TDLean.PureReal.PR.evalP_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_padd

/-- info: 'TDLean.PureReal.PR.evalP_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_pneg

/-- info: 'TDLean.PureReal.PR.evalP_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_pmul

/-- info: 'TDLean.PureReal.PR.evalP_znf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.evalP_znf

/-- info: 'TDLean.PureReal.PR.zpbeq_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.zpbeq_eq

/-- info: 'TDLean.PureReal.PR.pring_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.pring_sound

/-- info: 'TDLean.PureReal.PR.ptest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PR.ptest

/-- info: 'TDLean.PureReal.Bench.r01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r01

/-- info: 'TDLean.PureReal.Bench.r02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r02

/-- info: 'TDLean.PureReal.Bench.r03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r03

/-- info: 'TDLean.PureReal.Bench.r04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r04

/-- info: 'TDLean.PureReal.Bench.r05' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r05

/-- info: 'TDLean.PureReal.Bench.r06' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r06

/-- info: 'TDLean.PureReal.Bench.r07' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r07

/-- info: 'TDLean.PureReal.Bench.r08' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r08

/-- info: 'TDLean.PureReal.Bench.r09' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r09

/-- info: 'TDLean.PureReal.Bench.r10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r10

/-- info: 'TDLean.PureReal.Bench.r11' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r11

/-- info: 'TDLean.PureReal.Bench.r12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r12

/-- info: 'TDLean.PureReal.Bench.r13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r13

/-- info: 'TDLean.PureReal.Bench.r14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r14

/-- info: 'TDLean.PureReal.Bench.r15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r15

/-- info: 'TDLean.PureReal.Bench.r16' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r16

/-- info: 'TDLean.PureReal.Bench.r17' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r17

/-- info: 'TDLean.PureReal.Bench.r18' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r18

/-- info: 'TDLean.PureReal.Bench.r19' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r19

/-- info: 'TDLean.PureReal.Bench.r20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r20

/-- info: 'TDLean.PureReal.Bench.r21' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Bench.r21
