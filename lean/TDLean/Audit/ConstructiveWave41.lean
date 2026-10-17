/-
  TDLean.Audit.ConstructiveWave41 -- axiom guards for: Constructive ladder -- `sin`, `cos` on `ℂ`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTrig

/-! ### Constructive ladder -- `cos z = ½ (e^{iz} + e^{−iz})`, `sin z`; derivatives; `sin² + cos² = 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos

/-- info: 'TDLean.Constructive.Cx.sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.neg

/-- info: 'TDLean.Constructive.Cx.cos_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_hasDeriv

/-- info: 'TDLean.Constructive.Cx.sin_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin_hasDeriv

/-- info: 'TDLean.Constructive.Cx.cos_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_ofR

/-- info: 'TDLean.Constructive.Cx.sin_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin_ofR

/-- info: 'TDLean.Constructive.Cx.exp_mul_exp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_mul_exp_neg

/-- info: 'TDLean.Constructive.Cx.pyth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyth
