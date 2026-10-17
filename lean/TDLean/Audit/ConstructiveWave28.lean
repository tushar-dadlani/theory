/-
  TDLean.Audit.ConstructiveWave28 -- axiom guards for: Constructive ladder -- Taylor's theorem.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Taylor

/-! ### Constructive ladder -- the comparison mean value inequality; Taylor's theorem

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.mul_le_mul_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_le_mul_nonneg

/-- info: 'TDLean.Constructive.R.abs_of_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_of_nonneg

/-- info: 'TDLean.Constructive.R.cmp_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cmp_steps

/-- info: 'TDLean.Constructive.R.mean_value_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mean_value_cmp

/-- info: 'TDLean.Constructive.R.HasDerivOnR.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.congr

/-- info: 'TDLean.Constructive.R.HasDerivOnR.const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.const

/-- info: 'TDLean.Constructive.R.HasDerivOnR.const_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.const_mul

/-- info: 'TDLean.Constructive.R.HasDerivOnR.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.neg

/-- info: 'TDLean.Constructive.R.tq_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tq_bound

/-- info: 'TDLean.Constructive.R.tp_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tp_hasDeriv

/-- info: 'TDLean.Constructive.R.tsum_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tsum_hasDeriv

/-- info: 'TDLean.Constructive.R.trem_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.trem_hasDeriv

/-- info: 'TDLean.Constructive.R.trem_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.trem_self

/-- info: 'TDLean.Constructive.R.taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.taylor

/-- info: 'TDLean.Constructive.R.exp_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_taylor

/-- info: 'TDLean.Constructive.R.sin_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_taylor
