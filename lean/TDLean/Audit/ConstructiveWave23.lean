/-
  TDLean.Audit.ConstructiveWave23 -- axiom guards for: Constructive ladder -- `sin' = cos`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.TrigDeriv

/-! ### Constructive ladder -- `sin' = cos`, `cos' = −sin`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.wquad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.wquad

/-- info: 'TDLean.Constructive.cos_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cos_quad

/-- info: 'TDLean.Constructive.sin_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sin_quad

/-- info: 'TDLean.Constructive.quad_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.quad_shift

/-- info: 'TDLean.Constructive.R.ofSeries_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_quad

/-- info: 'TDLean.Constructive.R.ofSeries_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_abs_le

/-- info: 'TDLean.Constructive.R.cos_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_rem

/-- info: 'TDLean.Constructive.R.sin_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_rem

/-- info: 'TDLean.Constructive.R.sin_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_hasDerivR

/-- info: 'TDLean.Constructive.R.cos_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_hasDerivR
