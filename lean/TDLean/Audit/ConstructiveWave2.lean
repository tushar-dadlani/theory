/-
  TDLean.Audit.ConstructiveWave2 -- axiom guards for: Constructive ladder -- order and apartness.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Order

/-! ### Constructive ladder -- order and apartness

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.le_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_refl

/-- info: 'TDLean.Constructive.R.le_antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_antisymm

/-- info: 'TDLean.Constructive.R.le_of_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_eqv

/-- info: 'TDLean.Constructive.R.le_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_trans

/-- info: 'TDLean.Constructive.R.le_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_lt

/-- info: 'TDLean.Constructive.R.lt_irrefl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lt_irrefl

/-- info: 'TDLean.Constructive.R.apart_not_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.apart_not_eqv

/-- info: 'TDLean.Constructive.R.Apart.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Apart.symm

/-- info: 'TDLean.Constructive.R.Lt.toPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.toPos

/-- info: 'TDLean.Constructive.sqrt2_gt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sqrt2_gt_one

/-- info: 'TDLean.Constructive.Q.lt_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_of_le_of_lt

/-- info: 'TDLean.Constructive.Q.lt_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_of_lt_of_le

/-- info: 'TDLean.Constructive.Q.add_lt_add_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.add_lt_add_of_lt_of_le

