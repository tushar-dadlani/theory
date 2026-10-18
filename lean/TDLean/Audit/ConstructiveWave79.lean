/-
  TDLean.Audit.ConstructiveWave79 -- axiom guards for: Constructive ladder --
  `e(s) e(t) = e(s+t)`, `e(n) = 1`, and `∫₀¹ e(−nt) dt = 0` for `n ≥ 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFourier

/-! ### Constructive ladder -- `e(s)e(t) = e(s+t)`; `e(n) = 1`; `(e(κt))'`; `∫₀¹ e(−nt) dt = 0`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ofR_mul'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mul'

/-- info: 'TDLean.Constructive.Cx.ee_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_add

/-- info: 'TDLean.Constructive.Cx.ee_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_nat

/-- info: 'TDLean.Constructive.Cx.ee_negnat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_negnat

/-- info: 'TDLean.Constructive.Cx.eeS_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eeS_hasDerivR

/-- info: 'TDLean.Constructive.Cx.int_eeS_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_eeS_zero
