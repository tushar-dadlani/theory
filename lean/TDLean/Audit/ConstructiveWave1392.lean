/-
  TDLean.Audit.ConstructiveWave1392 -- axiom guards for: W1392: generalized primes satisfy the Euler-product inputs.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeurling

/-! ### W1392: generalized primes satisfy the Euler-product inputs

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.BSys.T_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.T_rem

/-- info: 'TDLean.Constructive.Cx.BSys.L_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.L_hasDeriv

/-- info: 'TDLean.Constructive.Cx.BSys.Z_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.Z_hasDeriv

/-- info: 'TDLean.Constructive.Cx.BSys.Z_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.Z_low

/-- info: 'TDLean.Constructive.Cx.BSys.Z_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.Z_apart

/-- info: 'TDLean.Constructive.Cx.BSys.logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BSys.logd

/-- info: 'TDLean.Constructive.Cx.bgr_pk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bgr_pk

/-- info: 'TDLean.Constructive.Cx.bgr_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bgr_tail

/-- info: 'TDLean.Constructive.Cx.ofGrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofGrowth

/-- info: 'TDLean.Constructive.Cx.growth_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.growth_low

/-- info: 'TDLean.Constructive.Cx.growth_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.growth_logd

