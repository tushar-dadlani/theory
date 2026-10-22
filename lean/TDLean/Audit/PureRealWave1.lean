/-
  TDLean.Audit.PureRealWave1 -- axiom guards for: axiom-free reals, R1: the integers as pairs of naturals
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Int

/-! ### R1: the integers as pairs of naturals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Z.eqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.eqv_refl

/-- info: 'TDLean.PureReal.Z.eqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.eqv_symm

/-- info: 'TDLean.PureReal.Z.eqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.eqv_trans

/-- info: 'TDLean.PureReal.Z.decEqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.decEqv

/-- info: 'TDLean.PureReal.Z.decLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.decLe

/-- info: 'TDLean.PureReal.Z.add_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_respects

/-- info: 'TDLean.PureReal.Z.neg_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.neg_respects

/-- info: 'TDLean.PureReal.Z.sub_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.sub_respects

/-- info: 'TDLean.PureReal.Z.mul_respects_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_respects_left

/-- info: 'TDLean.PureReal.Z.mul_comm_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_comm_eqv

/-- info: 'TDLean.PureReal.Z.mul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_respects

/-- info: 'TDLean.PureReal.Z.le_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_refl

/-- info: 'TDLean.PureReal.Z.le_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_eqv

/-- info: 'TDLean.PureReal.Z.le_of_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_of_witness

/-- info: 'TDLean.PureReal.Z.witness_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.witness_of_le

/-- info: 'TDLean.PureReal.Z.le_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_trans

/-- info: 'TDLean.PureReal.Z.le_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_antisymm

/-- info: 'TDLean.PureReal.Z.le_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_total

/-- info: 'TDLean.PureReal.Z.le_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.le_respects

/-- info: 'TDLean.PureReal.Z.add_le_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.add_le_add

/-- info: 'TDLean.PureReal.Z.lt_irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.lt_irrefl

/-- info: 'TDLean.PureReal.Z.mul_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.mul_nonneg

/-- info: 'TDLean.PureReal.Z.ofNat_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_add

/-- info: 'TDLean.PureReal.Z.ofNat_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_mul

/-- info: 'TDLean.PureReal.Z.ofNat_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_le

/-- info: 'TDLean.PureReal.Z.ofNat_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.ofNat_inj

/-- info: 'TDLean.PureReal.Z.natAbs_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.natAbs_of_le

/-- info: 'TDLean.PureReal.Z.natAbs_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.natAbs_of_ge

/-- info: 'TDLean.PureReal.Z.natAbs_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.natAbs_neg

/-- info: 'TDLean.PureReal.Z.natAbs_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Z.natAbs_respects
