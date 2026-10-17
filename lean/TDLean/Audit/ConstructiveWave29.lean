/-
  TDLean.Audit.ConstructiveWave29 -- axiom guards for: Constructive ladder -- `sin (π/2) = 1`
  and the uniqueness of `π/2`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.PiFacts

/-! ### Constructive ladder -- `sin (π/2) = 1`; `π/2` is the only zero of `cos` in `[1, 2]`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.ofQ_le_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofQ_le_reflect

/-- info: 'TDLean.Constructive.Q.clamp12_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.clamp12_close

/-- info: 'TDLean.Constructive.R.near12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.near12

/-- info: 'TDLean.Constructive.R.sin_ge_third_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ge_third_real

/-- info: 'TDLean.Constructive.R.eqv_one_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_one_of_sq

/-- info: 'TDLean.Constructive.R.sin_piHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_piHalf

/-- info: 'TDLean.Constructive.R.HasDerivOnR.id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.id

/-- info: 'TDLean.Constructive.R.cos_slope_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_slope_real

/-- info: 'TDLean.Constructive.R.le_of_cos_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_cos_eqv

/-- info: 'TDLean.Constructive.R.cos_zero_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_zero_unique
