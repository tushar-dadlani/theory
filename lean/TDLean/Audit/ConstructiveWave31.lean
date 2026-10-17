/-
  TDLean.Audit.ConstructiveWave31 -- axiom guards for: Constructive ladder -- `arctan`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Arctan

/-! ### Constructive ladder -- `arctan x = ∫₀ˣ dt/(1 + t²)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.one_add_sq_mul_atanF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.one_add_sq_mul_atanF

/-- info: 'TDLean.Constructive.R.atanF_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanF_ucOn

/-- info: 'TDLean.Constructive.R.Gr_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Gr_respects

/-- info: 'TDLean.Constructive.R.atanK_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanK_hasDeriv

/-- info: 'TDLean.Constructive.R.atanK_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanK_indep

/-- info: 'TDLean.Constructive.R.arctan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan

/-- info: 'TDLean.Constructive.R.arctan_eqv_atanK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_eqv_atanK

/-- info: 'TDLean.Constructive.R.HasDerivOnR.congrF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.congrF

/-- info: 'TDLean.Constructive.R.arctan_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_hasDeriv

/-- info: 'TDLean.Constructive.R.arctan_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_zero

/-- info: 'TDLean.Constructive.R.arctan_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_respects

/-- info: 'TDLean.Constructive.R.abs_arctan_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_arctan_le

/-- info: 'TDLean.Constructive.R.arctan_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_neg
