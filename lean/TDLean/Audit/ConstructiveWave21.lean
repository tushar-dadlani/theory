/-
  TDLean.Audit.ConstructiveWave21 -- axiom guards for: Constructive ladder -- `sin² + cos² = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Pyth

/-! ### Constructive ladder -- `sin² x + cos² x = 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.re_im_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.re_im_mul

/-- info: 'TDLean.Constructive.cosT_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cosT_sum

/-- info: 'TDLean.Constructive.sinT_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sinT_sum

/-- info: 'TDLean.Constructive.tri_eq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tri_eq_one

/-- info: 'TDLean.Constructive.dom_prod_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.dom_prod_err

/-- info: 'TDLean.Constructive.pyth_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pyth_rat

/-- info: 'TDLean.Constructive.pyth_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pyth_small

/-- info: 'TDLean.Constructive.R.pyth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pyth
