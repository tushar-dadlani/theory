/-
  TDLean.Audit.ConstructiveWave58 -- axiom guards for: Constructive ladder -- the 3–4–1
  inequality for `ζ`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeta341

/-! ### Constructive ladder -- `|ζ(σ)|⁶ |ζ(σ+it)|⁸ |ζ(σ+2it)|² ≥ 1` on `σ ≥ 1 + 1/(j+1)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.normSq_one_sub_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_one_sub_exp

/-- info: 'TDLean.Constructive.Cx.normSq_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_euler

/-- info: 'TDLean.Constructive.Cx.rpow_le_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_le_half

/-- info: 'TDLean.Constructive.Cx.prime_341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prime_341

/-- info: 'TDLean.Constructive.Cx.triple_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.triple_le_one

/-- info: 'TDLean.Constructive.R.pw_le_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_le_pw

/-- info: 'TDLean.Constructive.R.bernoulli' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.bernoulli

/-- info: 'TDLean.Constructive.Cx.normSq_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ge

/-- info: 'TDLean.Constructive.Cx.prod_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_lower

/-- info: 'TDLean.Constructive.Cx.zeta_341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_341
