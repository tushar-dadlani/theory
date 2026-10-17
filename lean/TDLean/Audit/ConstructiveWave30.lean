/-
  TDLean.Audit.ConstructiveWave30 -- axiom guards for: Constructive ladder -- Taylor's theorem
  to the left.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.TaylorLeft

/-! ### Constructive ladder -- Taylor's theorem for `y ≤ x`, by reflection

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.HasDerivOnR.comp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.comp_neg

/-- info: 'TDLean.Constructive.R.HasDerivOnR.alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.alt

/-- info: 'TDLean.Constructive.R.tq_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tq_neg

/-- info: 'TDLean.Constructive.R.reflD_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.reflD_hasDeriv

/-- info: 'TDLean.Constructive.R.tsum_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tsum_refl

/-- info: 'TDLean.Constructive.R.taylor_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.taylor_left

/-- info: 'TDLean.Constructive.R.exp_taylor_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_taylor_left

/-- info: 'TDLean.Constructive.R.sin_taylor_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_taylor_left
