/-
  TDLean.Audit.ConstructiveWave51 -- axiom guards for: Constructive ladder -- `ζ(s) = Σ n^{-s}`
  on `Re s ≥ 1 + 1/(j+1)`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeta

/-! ### Constructive ladder -- `ζ` with an explicit modulus, uniformly on a half-plane

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.exp_mul_lnat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_mul_lnat

/-- info: 'TDLean.Constructive.R.rpow_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_small

/-- info: 'TDLean.Constructive.R.rpow_tele'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_tele'

/-- info: 'TDLean.Constructive.Cx.zeta_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_tail

/-- info: 'TDLean.Constructive.Cx.zeta_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_close

/-- info: 'TDLean.Constructive.Cx.zeta_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_err

/-- info: 'TDLean.Constructive.Cx.zeta_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_spec

/-- info: 'TDLean.Constructive.Cx.zeta_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eqv

/-- info: 'TDLean.Constructive.Cx.zeta_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_norm_le

/-- info: 'TDLean.Constructive.Cx.zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta
