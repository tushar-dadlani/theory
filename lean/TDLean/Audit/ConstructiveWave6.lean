/-
  TDLean.Audit.ConstructiveWave6 -- axiom guards for: Constructive ladder -- `exp x > 0`, `exp (−x) = 1/exp x`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpPos

/-! ### Constructive ladder -- `exp x > 0`, with its witness; `exp (−x) = 1/exp x`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.one_le_tay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.one_le_tay

/-- info: 'TDLean.Constructive.tay_respects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_respects

/-- info: 'TDLean.Constructive.lower_of_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lower_of_mul

/-- info: 'TDLean.Constructive.tay_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_lower

/-- info: 'TDLean.Constructive.R.expPosBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.expPosBound

/-- info: 'TDLean.Constructive.R.PosBound.toPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.PosBound.toPos

/-- info: 'TDLean.Constructive.R.exp_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_pos

/-- info: 'TDLean.Constructive.R.invExp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.invExp

/-- info: 'TDLean.Constructive.R.add_neg_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.add_neg_eqv

/-- info: 'TDLean.Constructive.R.exp_mul_exp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_mul_exp_neg

/-- info: 'TDLean.Constructive.sub_inv_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sub_inv_eqv

/-- info: 'TDLean.Constructive.R.eqv_inv_of_mul_eqv_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_inv_of_mul_eqv_one

/-- info: 'TDLean.Constructive.R.exp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_neg
