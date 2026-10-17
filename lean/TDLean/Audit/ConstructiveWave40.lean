/-
  TDLean.Audit.ConstructiveWave40 -- axiom guards for: Constructive ladder -- the product and
  chain rules in `ℂ`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRules

/-! ### Constructive ladder -- `(F₁ F₂)'`, `(F ∘ K)'` in `ℂ`; `(exp (c z))'`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.prod_rem_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_rem_eqv

/-- info: 'TDLean.Constructive.Cx.chain_rem_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_rem_eqv

/-- info: 'TDLean.Constructive.Cx.norm_mul_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_le_of

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.mul

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.comp

/-- info: 'TDLean.Constructive.Cx.exp_mul_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_mul_hasDeriv
