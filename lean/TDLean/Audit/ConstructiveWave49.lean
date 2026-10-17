/-
  TDLean.Audit.ConstructiveWave49 -- axiom guards for: Constructive ladder -- zeros, apartness
  from zero, and `1/z`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZero

/-! ### Constructive ladder -- a zero is `F z = 0`, exactly "not apart from `0`"

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.le_zero_of_not_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_zero_of_not_pos

/-- info: 'TDLean.Constructive.R.lower_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lower_of_pos

/-- info: 'TDLean.Constructive.Cx.Apart0.not_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Apart0.not_eqv

/-- info: 'TDLean.Constructive.Cx.eqv_zero_of_not_apart0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_zero_of_not_apart0

/-- info: 'TDLean.Constructive.Cx.isZero_iff_not_apart0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isZero_iff_not_apart0

/-- info: 'TDLean.Constructive.Cx.ZeroFreeOn.not_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZeroFreeOn.not_zero

/-- info: 'TDLean.Constructive.Cx.normSq_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_lower

/-- info: 'TDLean.Constructive.Cx.mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_inv

/-- info: 'TDLean.Constructive.Cx.exp_zeroFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_zeroFree

/-- info: 'TDLean.Constructive.Cx.exp_not_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_not_zero

/-- info: 'TDLean.Constructive.Cx.sin_pi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin_pi_zero

/-- info: 'TDLean.Constructive.Cx.cos_piHalf_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_piHalf_zero

/-- info: 'TDLean.Constructive.Cx.one_sub_zeroFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_sub_zeroFree
