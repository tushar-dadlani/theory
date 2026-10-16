/-
  TDLean.Audit.ConstructiveWave10 -- axiom guards for: Constructive ladder -- real algebra by
  reflection; sum, product and chain rules.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.DerivRules

/-! ### Constructive ladder -- real algebra by reflection; sum, product and chain rules

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.RE.approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.approx

/-- info: 'TDLean.Constructive.RE.eqv'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.eqv'

/-- info: 'TDLean.Constructive.RE.le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.le'

/-- info: 'TDLean.Constructive.RE.eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.eqv

/-- info: 'TDLean.Constructive.RE.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.le

/-- info: 'TDLean.Constructive.R.add_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.add_mul

/-- info: 'TDLean.Constructive.R.mul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_assoc

/-- info: 'TDLean.Constructive.R.abs_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_add_le

/-- info: 'TDLean.Constructive.R.add_le_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.add_le_add

/-- info: 'TDLean.Constructive.R.mul_le_mul_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_le_mul_ofQ

/-- info: 'TDLean.Constructive.R.abs_mul_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_mul_le_of

/-- info: 'TDLean.Constructive.R.mul_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_comm

/-- info: 'TDLean.Constructive.R.HasDerivOnR.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.add

/-- info: 'TDLean.Constructive.R.HasDerivOnR.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.mul

/-- info: 'TDLean.Constructive.R.HasDerivOnR.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.comp
