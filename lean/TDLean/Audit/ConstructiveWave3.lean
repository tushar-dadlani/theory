/-
  TDLean.Audit.ConstructiveWave3 -- axiom guards for: Constructive ladder -- cotransitivity, `*` respects `=`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Order

/-! ### Constructive ladder -- cotransitivity, `*` respects `=`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Q.lt_of_not_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_of_not_le

/-- info: 'TDLean.Constructive.Q.lt_of_add_lt_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_of_add_lt_add_right

/-- info: 'TDLean.Constructive.Q.lt_of_double_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_of_double_lt

/-- info: 'TDLean.Constructive.Q.gap_frac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.gap_frac

/-- info: 'TDLean.Constructive.Q.le_of_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.le_of_eqv

/-- info: 'TDLean.Constructive.Q.lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.lt_trans

/-- info: 'TDLean.Constructive.R.cotrans_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cotrans_eqv

/-- info: 'TDLean.Constructive.R.cotrans_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cotrans_key

/-- info: 'TDLean.Constructive.R.Lt.cotrans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.cotrans

/-- info: 'TDLean.Constructive.R.cross_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cross_close

/-- info: 'TDLean.Constructive.R.err8_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.err8_eqv

/-- info: 'TDLean.Constructive.R.le_mul_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_mul_idx

/-- info: 'TDLean.Constructive.R.mul_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_respects
