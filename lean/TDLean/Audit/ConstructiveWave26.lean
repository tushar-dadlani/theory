/-
  TDLean.Audit.ConstructiveWave26 -- axiom guards for: Constructive ladder -- `π`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Pi

/-! ### Constructive ladder -- `π` as twice the zero of `cos` in `[1, 2]`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.sinT_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sinT_ge

/-- info: 'TDLean.Constructive.R.sin_ofQ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ofQ_ge

/-- info: 'TDLean.Constructive.R.mul_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_nonneg

/-- info: 'TDLean.Constructive.R.mul_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_ge

/-- info: 'TDLean.Constructive.R.cos_slope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_slope

/-- info: 'TDLean.Constructive.R.ofSeries_ofQ_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_ofQ_close

/-- info: 'TDLean.Constructive.pzA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pzA

/-- info: 'TDLean.Constructive.pzInv_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pzInv_all

/-- info: 'TDLean.Constructive.pz_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pz_nest

/-- info: 'TDLean.Constructive.R.piHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.piHalf

/-- info: 'TDLean.Constructive.R.cos_piHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_piHalf

/-- info: 'TDLean.Constructive.R.pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pi

/-- info: 'TDLean.Constructive.R.two_le_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.two_le_pi

/-- info: 'TDLean.Constructive.R.pi_le_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pi_le_four

/-- info: 'TDLean.Constructive.R.cos_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_pi

/-- info: 'TDLean.Constructive.R.sin_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_pi

/-- info: 'TDLean.Constructive.R.sin_add_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_add_pi

/-- info: 'TDLean.Constructive.R.cos_add_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_add_pi

/-- info: 'TDLean.Constructive.R.sin_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_periodic

/-- info: 'TDLean.Constructive.R.cos_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_periodic
