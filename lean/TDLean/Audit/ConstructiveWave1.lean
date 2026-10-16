/-
  TDLean.Audit.ConstructiveWave1 -- axiom guards for: Constructive ladder -- rationals to analysis, choice-free.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Complete
import TDLean.Constructive.Continuous
import TDLean.Constructive.E
import TDLean.Constructive.Rat
import TDLean.Constructive.Real

/-! ### Constructive ladder -- rationals to analysis, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Q.inv_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.inv_sub_le

/-- info: 'TDLean.Constructive.Q.le_add_of_abs_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.le_add_of_abs_sub_le

/-- info: 'TDLean.Constructive.Q.le_of_add_le_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.le_of_add_le_add_right

/-- info: 'TDLean.Constructive.Q.eqv_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.eqv_trans

/-- info: 'TDLean.Constructive.Q.le_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.le_trans

/-- info: 'TDLean.Constructive.Q.add_respects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.add_respects

/-- info: 'TDLean.Constructive.Q.mul_respects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.mul_respects

/-- info: 'TDLean.Constructive.Q.add_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.add_comm

/-- info: 'TDLean.Constructive.Q.mul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.mul_assoc

/-- info: 'TDLean.Constructive.Q.mul_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.mul_add

/-- info: 'TDLean.Constructive.Q.abs_add_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.abs_add_le

/-- info: 'TDLean.Constructive.Q.le_of_forall_le_add_frac' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.le_of_forall_le_add_frac

/-- info: 'TDLean.Constructive.Q.abs_sub_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.abs_sub_le_of

/-- info: 'TDLean.Constructive.isqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.isqrt

/-- info: 'TDLean.Constructive.isqrt_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.isqrt_spec

/-- info: 'TDLean.Constructive.isqrt_eq_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.isqrt_eq_of

/-- info: 'TDLean.Constructive.R.Pos.margin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Pos.margin

/-- info: 'TDLean.Constructive.R.Pos.toPosBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Pos.toPosBound

/-- info: 'TDLean.Constructive.R.eqv_of_eventually' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_of_eventually

/-- info: 'TDLean.Constructive.R.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.inv

/-- info: 'TDLean.Constructive.R.mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_inv

/-- info: 'TDLean.Constructive.sqrt2_posBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqrt2_posBound

/-- info: 'TDLean.Constructive.invSqrt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.invSqrt2

/-- info: 'TDLean.Constructive.R.eqv_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_refl

/-- info: 'TDLean.Constructive.R.eqv_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_symm

/-- info: 'TDLean.Constructive.R.eqv_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_trans

/-- info: 'TDLean.Constructive.R.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.add

/-- info: 'TDLean.Constructive.R.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.neg

/-- info: 'TDLean.Constructive.R.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul

/-- info: 'TDLean.Constructive.R.bound_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.bound_spec

/-- info: 'TDLean.Constructive.R.add_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.add_respects

/-- info: 'TDLean.Constructive.R.neg_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.neg_respects

/-- info: 'TDLean.Constructive.sqrt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqrt2

/-- info: 'TDLean.Constructive.sqrt2_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqrt2_pos

/-- info: 'TDLean.Constructive.sqrt2_mul_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqrt2_mul_self

/-- info: 'TDLean.Constructive.UCFun.apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.UCFun.apply

/-- info: 'TDLean.Constructive.UCFun.double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.UCFun.double

/-- info: 'TDLean.Constructive.CauchySeq.lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CauchySeq.lim

/-- info: 'TDLean.Constructive.CauchySeq.lim_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CauchySeq.lim_spec

/-- info: 'TDLean.Constructive.tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tail

/-- info: 'TDLean.Constructive.eSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.eSeq

/-- info: 'TDLean.Constructive.e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.e

