/-
  TDLean.Audit.ConstructiveWave32 -- axiom guards for: Constructive ladder -- Grönwall,
  `tan (arctan x) = x`, `π = 4 arctan 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ArctanTan

/-! ### Constructive ladder -- Grönwall; `tan (arctan x) = x`; `π = 4 arctan 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.tq_bound_tm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.tq_bound_tm

/-- info: 'TDLean.Constructive.R.gronwall_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.gronwall_steps

/-- info: 'TDLean.Constructive.R.gronwall_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.gronwall_pos

/-- info: 'TDLean.Constructive.Q.clampK_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.clampK_close

/-- info: 'TDLean.Constructive.R.nearK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.nearK

/-- info: 'TDLean.Constructive.R.gronwall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.gronwall

/-- info: 'TDLean.Constructive.R.atanG_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanG_identity

/-- info: 'TDLean.Constructive.R.atanG_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanG_hasDeriv

/-- info: 'TDLean.Constructive.R.sin_arctan_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_arctan_on

/-- info: 'TDLean.Constructive.R.sin_arctan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_arctan

/-- info: 'TDLean.Constructive.R.inv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.inv_nonneg

/-- info: 'TDLean.Constructive.R.atanF_ge_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.atanF_ge_half

/-- info: 'TDLean.Constructive.R.arctan_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_one_ge

/-- info: 'TDLean.Constructive.R.arctan_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_one_le

/-- info: 'TDLean.Constructive.R.pi_eq_four_arctan_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pi_eq_four_arctan_one
