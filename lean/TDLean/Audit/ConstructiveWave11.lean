/-
  TDLean.Audit.ConstructiveWave11 -- axiom guards for: Constructive ladder -- `log' = 1/x`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.LogDeriv

/-! ### Constructive ladder -- `log' = 1/x`; the inverse Lipschitz bound of `exp`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.clampLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampLo

/-- info: 'TDLean.Constructive.R.clamp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clamp_eqv

/-- info: 'TDLean.Constructive.R.logC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logC

/-- info: 'TDLean.Constructive.R.invC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.invC

/-- info: 'TDLean.Constructive.R.logC_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logC_bound

/-- info: 'TDLean.Constructive.R.invC_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.invC_bound

/-- info: 'TDLean.Constructive.tay_inv_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_inv_lip

/-- info: 'TDLean.Constructive.R.exp_inv_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_inv_lip

/-- info: 'TDLean.Constructive.R.HasDerivOnPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnPos

/-- info: 'TDLean.Constructive.R.log_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_hasDeriv
