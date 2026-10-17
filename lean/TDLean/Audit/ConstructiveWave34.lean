/-
  TDLean.Audit.ConstructiveWave34 -- axiom guards for: Constructive ladder -- `arctan (tan y) = y`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ArctanInv

/-! ### Constructive ladder -- `|arctan t| ≤ π/2`; the zeros of `sin`; `arctan (tan y) = y`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.le_of_le_imp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_le_imp

/-- info: 'TDLean.Constructive.R.le_of_cos_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_cos_le

/-- info: 'TDLean.Constructive.R.piHalf_le_85' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.piHalf_le_85

/-- info: 'TDLean.Constructive.R.le_piHalf_of_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_piHalf_of_cos

/-- info: 'TDLean.Constructive.R.abs_le_piHalf_of_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_le_piHalf_of_cos

/-- info: 'TDLean.Constructive.R.abs_arctan_le_piHalf_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_arctan_le_piHalf_on

/-- info: 'TDLean.Constructive.R.abs_arctan_le_piHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_arctan_le_piHalf

/-- info: 'TDLean.Constructive.R.abs_sin_ofQ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sin_ofQ_ge

/-- info: 'TDLean.Constructive.R.eqv_zero_of_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_sin

/-- info: 'TDLean.Constructive.R.eqv_zero_of_sin_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_sin_cos

/-- info: 'TDLean.Constructive.R.tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tan

/-- info: 'TDLean.Constructive.R.tan_mul_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tan_mul_cos

/-- info: 'TDLean.Constructive.R.arctan_tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_tan
