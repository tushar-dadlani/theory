/-
  TDLean.Audit.PureRealWave4 -- axiom guards for: axiom-free reals, R4: the real numbers, their
  order, and algebra by reflection (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.RAlg

/-! ### R4: the reals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.Eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Eqv

/-- info: 'TDLean.PureReal.R.eqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_refl

/-- info: 'TDLean.PureReal.R.eqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_symm

/-- info: 'TDLean.PureReal.R.eqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_trans

/-- info: 'TDLean.PureReal.R.ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ

/-- info: 'TDLean.PureReal.R.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add

/-- info: 'TDLean.PureReal.R.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg

/-- info: 'TDLean.PureReal.R.bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.bound

/-- info: 'TDLean.PureReal.R.one_le_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.one_le_bound

/-- info: 'TDLean.PureReal.R.bound_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.bound_spec

/-- info: 'TDLean.PureReal.R.mul_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_bound

/-- info: 'TDLean.PureReal.R.midx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.midx

/-- info: 'TDLean.PureReal.R.mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul

/-- info: 'TDLean.PureReal.R.add_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_respects

/-- info: 'TDLean.PureReal.R.neg_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg_respects

/-- info: 'TDLean.PureReal.R.eqv_of_eventually' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.eqv_of_eventually

/-- info: 'TDLean.PureReal.R.err4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.err4

/-- info: 'TDLean.PureReal.R.cross_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cross_close

/-- info: 'TDLean.PureReal.R.err8_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.err8_eqv

/-- info: 'TDLean.PureReal.R.le_midx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_midx

/-- info: 'TDLean.PureReal.R.mul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_respects

/-- info: 'TDLean.PureReal.R.PosBound.idx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.idx

/-- info: 'TDLean.PureReal.R.PosBound.le_idx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.le_idx

/-- info: 'TDLean.PureReal.R.PosBound.idx_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.PosBound.idx_ge

/-- info: 'TDLean.PureReal.R.inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.inv

/-- info: 'TDLean.PureReal.R.Pos.thr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Pos.thr

/-- info: 'TDLean.PureReal.R.Pos.margin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Pos.margin

/-- info: 'TDLean.PureReal.R.Pos.toPosBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Pos.toPosBound

/-- info: 'TDLean.PureReal.R.two_err_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.two_err_le

/-- info: 'TDLean.PureReal.R.mul_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_inv

/-- info: 'TDLean.PureReal.Q.abs_sub_comm'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_sub_comm'

/-- info: 'TDLean.PureReal.Q.abs_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_abs

/-- info: 'TDLean.PureReal.Q.abs_abs_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.abs_abs_sub_le

/-- info: 'TDLean.PureReal.Q.mul_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_nonneg

/-- info: 'TDLean.PureReal.Q.le_add_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_add_trans

/-- info: 'TDLean.PureReal.Q.lt_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_trans

/-- info: 'TDLean.PureReal.Q.le_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.le_of_eqv

/-- info: 'TDLean.PureReal.R.abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs

/-- info: 'TDLean.PureReal.R.Le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Le

/-- info: 'TDLean.PureReal.R.Apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Apart

/-- info: 'TDLean.PureReal.R.le_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_refl

/-- info: 'TDLean.PureReal.R.le_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_antisymm

/-- info: 'TDLean.PureReal.R.le_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_eqv

/-- info: 'TDLean.PureReal.R.ofQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ofQ_le

/-- info: 'TDLean.PureReal.R.le_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_trans

/-- info: 'TDLean.PureReal.R.le_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_lt

/-- info: 'TDLean.PureReal.R.lt_irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lt_irrefl

/-- info: 'TDLean.PureReal.R.apart_not_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.apart_not_eqv

/-- info: 'TDLean.PureReal.R.Apart.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Apart.symm

/-- info: 'TDLean.PureReal.R.Lt.toPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lt.toPos

/-- info: 'TDLean.PureReal.R.le_of_eventually' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_eventually

/-- info: 'TDLean.PureReal.R.Lt.cidx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lt.cidx

/-- info: 'TDLean.PureReal.R.cotrans_key' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cotrans_key

/-- info: 'TDLean.PureReal.R.Lt.cotrans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.Lt.cotrans

/-- info: 'TDLean.PureReal.RE.toR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.toR

/-- info: 'TDLean.PureReal.RE.ev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.ev

/-- info: 'TDLean.PureReal.RE.bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.bd

/-- info: 'TDLean.PureReal.RE.lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.lip

/-- info: 'TDLean.PureReal.RE.err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.err

/-- info: 'TDLean.PureReal.RE.ev_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.ev_bd

/-- info: 'TDLean.PureReal.RE.ev_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.ev_lip

/-- info: 'TDLean.PureReal.RE.rd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.rd

/-- info: 'TDLean.PureReal.RE.shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.shift

/-- info: 'TDLean.PureReal.RE.abs_le_add_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.abs_le_add_sub

/-- info: 'TDLean.PureReal.RE.le_two_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.le_two_succ

/-- info: 'TDLean.PureReal.RE.approx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.approx

/-- info: 'TDLean.PureReal.RE.eqv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.eqv'

/-- info: 'TDLean.PureReal.RE.le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.le'

/-- info: 'TDLean.PureReal.RE.env' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.env

/-- info: 'TDLean.PureReal.RE.envB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.envB

/-- info: 'TDLean.PureReal.RE.env_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.env_bound

/-- info: 'TDLean.PureReal.RE.eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.eqv

/-- info: 'TDLean.PureReal.RE.le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.le

/-- info: 'TDLean.PureReal.R.add_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_mul

/-- info: 'TDLean.PureReal.R.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_assoc

/-- info: 'TDLean.PureReal.R.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_comm

/-- info: 'TDLean.PureReal.R.add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_comm

/-- info: 'TDLean.PureReal.R.add_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_assoc

/-- info: 'TDLean.PureReal.R.add_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_neg

/-- info: 'TDLean.PureReal.R.abs_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_add_le
