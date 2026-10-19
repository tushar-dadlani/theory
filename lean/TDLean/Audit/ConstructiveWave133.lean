/-
  TDLean.Audit.ConstructiveWave133 -- axiom guards for: Constructive ladder --
  integral comparison, sin at real points, the Gaussian Fourier transform.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGaussFT

/-! ### Constructive ladder -- Fejér prep, `ĝ`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.integral_abs_le_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_abs_le_int

/-- info: 'TDLean.Constructive.R.sin_ge_half_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ge_half_real

/-- info: 'TDLean.Constructive.R.sin_ge_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ge_mid

/-- info: 'TDLean.Constructive.Cx.gft_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gft_pt

/-- info: 'TDLean.Constructive.Cx.gft_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gft_locuc

/-- info: 'TDLean.Constructive.Cx.gft_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gft_tdecay

/-- info: 'TDLean.Constructive.Cx.gauss_ft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_ft
