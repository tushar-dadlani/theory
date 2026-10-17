/-
  TDLean.Audit.ConstructiveWave42 -- axiom guards for: Constructive ladder -- `exp` injective on
  every strip of width `< 2π`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpInjWide

/-! ### Constructive ladder -- the zeros of `sin` on `(−π, π)`; `exp` injective on wide strips

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sin_pi_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_pi_sub

/-- info: 'TDLean.Constructive.R.pi_le_165' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pi_le_165

/-- info: 'TDLean.Constructive.R.le_zero_of_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_zero_of_sin

/-- info: 'TDLean.Constructive.R.eqv_zero_of_sin_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_sin_wide

/-- info: 'TDLean.Constructive.R.eqv_zero_of_cis_one_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_cis_one_wide

/-- info: 'TDLean.Constructive.Cx.exp_inj_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inj_wide
