/-
  TDLean.Audit.ConstructiveWave68 -- axiom guards for: Constructive ladder --
  `Λ(p) = log p`, `L = Φ + P₂` and `P₂ = R`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPrimePowers

/-! ### Constructive ladder -- `Λ(p) = log p`; `0 ≤ Λ₂ ≤ log`; `L = Φ + P₂`; `P₂ = R`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.lamC_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lamC_other

/-- info: 'TDLean.Constructive.lamC_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lamC_self

/-- info: 'TDLean.Constructive.R.vonM_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vonM_prime

/-- info: 'TDLean.Constructive.R.p2c_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.p2c_prime

/-- info: 'TDLean.Constructive.R.p2c_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.p2c_comp

/-- info: 'TDLean.Constructive.R.p2c_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.p2c_nonneg

/-- info: 'TDLean.Constructive.R.p2c_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.p2c_le

/-- info: 'TDLean.Constructive.Cx.p2T_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p2T_bound

/-- info: 'TDLean.Constructive.Cx.wl_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_cond

/-- info: 'TDLean.Constructive.Cx.lamT_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamT_split

/-- info: 'TDLean.Constructive.Cx.L_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L_split

/-- info: 'TDLean.Constructive.Cx.P2_eq_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P2_eq_R
