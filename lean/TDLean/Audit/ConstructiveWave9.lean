/-
  TDLean.Audit.ConstructiveWave9 -- axiom guards for: Constructive ladder -- derivatives.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Deriv

/-! ### Constructive ladder -- derivatives with a modulus of differentiability

`exp' = exp` at rational and at real points.

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.tm2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm2_le

/-- info: 'TDLean.Constructive.tay_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_quad

/-- info: 'TDLean.Constructive.tay_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_deriv

/-- info: 'TDLean.Constructive.R.abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs

/-- info: 'TDLean.Constructive.R.HasDerivOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOn

/-- info: 'TDLean.Constructive.R.ofQ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofQ_le

/-- info: 'TDLean.Constructive.R.exp_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_quad

/-- info: 'TDLean.Constructive.R.exp_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_hasDeriv

/-- info: 'TDLean.Constructive.R.id_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.id_hasDeriv

/-- info: 'TDLean.Constructive.R.le_of_eventually' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_eventually

/-- info: 'TDLean.Constructive.deriv_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.deriv_core

/-- info: 'TDLean.Constructive.quad_to_lin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.quad_to_lin

/-- info: 'TDLean.Constructive.R.HasDerivOnR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR

/-- info: 'TDLean.Constructive.read_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.read_le

/-- info: 'TDLean.Constructive.R.exp_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_hasDerivR
