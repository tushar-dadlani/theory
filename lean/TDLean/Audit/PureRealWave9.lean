/-
  TDLean.Audit.PureRealWave9 -- axiom guards for: C1, the complex numbers with no axioms at all
  (pairs of axiom-free reals, identities by reflection to two pring calls, apartness from zero as data,
  the reciprocal with z * z^-1 = 1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Complex

/-! ### C1: the complex numbers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C

/-- info: 'TDLean.PureReal.C.Eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Eqv

/-- info: 'TDLean.PureReal.C.eqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_refl

/-- info: 'TDLean.PureReal.C.eqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_symm

/-- info: 'TDLean.PureReal.C.eqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_trans

/-- info: 'TDLean.PureReal.C.ofR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR

/-- info: 'TDLean.PureReal.C.zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero

/-- info: 'TDLean.PureReal.C.one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one

/-- info: 'TDLean.PureReal.C.I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.I

/-- info: 'TDLean.PureReal.C.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add

/-- info: 'TDLean.PureReal.C.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg

/-- info: 'TDLean.PureReal.C.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul

/-- info: 'TDLean.PureReal.C.conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj

/-- info: 'TDLean.PureReal.C.normSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq

/-- info: 'TDLean.PureReal.C.add_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_respects

/-- info: 'TDLean.PureReal.C.neg_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg_respects

/-- info: 'TDLean.PureReal.C.mul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_respects

/-- info: 'TDLean.PureReal.C.conj_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_respects

/-- info: 'TDLean.PureReal.C.normSq_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_respects

/-- info: 'TDLean.PureReal.C.ofR_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_respects

/-- info: 'TDLean.PureReal.CE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE

/-- info: 'TDLean.PureReal.CE.get' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.get

/-- info: 'TDLean.PureReal.CE.toC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.toC

/-- info: 'TDLean.PureReal.CE.flat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.flat

/-- info: 'TDLean.PureReal.CE.parts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.parts

/-- info: 'TDLean.PureReal.CE.reE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.reE

/-- info: 'TDLean.PureReal.CE.imE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.imE

/-- info: 'TDLean.PureReal.CE.env_flat_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.env_flat_re

/-- info: 'TDLean.PureReal.CE.env_flat_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.env_flat_im

/-- info: 'TDLean.PureReal.CE.parts_toR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.parts_toR

/-- info: 'TDLean.PureReal.CE.eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.eqv

/-- info: 'TDLean.PureReal.C.add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_comm

/-- info: 'TDLean.PureReal.C.add_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_assoc

/-- info: 'TDLean.PureReal.C.add_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero

/-- info: 'TDLean.PureReal.C.add_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_neg

/-- info: 'TDLean.PureReal.C.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_comm

/-- info: 'TDLean.PureReal.C.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_assoc

/-- info: 'TDLean.PureReal.C.mul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_one

/-- info: 'TDLean.PureReal.C.mul_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_add

/-- info: 'TDLean.PureReal.C.I_mul_I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.I_mul_I

/-- info: 'TDLean.PureReal.C.re_add_I_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_add_I_im

/-- info: 'TDLean.PureReal.C.conj_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_add

/-- info: 'TDLean.PureReal.C.conj_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_mul

/-- info: 'TDLean.PureReal.C.conj_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_conj

/-- info: 'TDLean.PureReal.C.mul_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_conj

/-- info: 'TDLean.PureReal.C.normSq_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_mul

/-- info: 'TDLean.PureReal.C.CApart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CApart

/-- info: 'TDLean.PureReal.C.inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv

/-- info: 'TDLean.PureReal.C.mul_ofR_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_ofR_assoc

/-- info: 'TDLean.PureReal.C.ofR_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_mul

/-- info: 'TDLean.PureReal.C.mul_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_inv

/-- info: 'TDLean.PureReal.C.I_apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.I_apart
