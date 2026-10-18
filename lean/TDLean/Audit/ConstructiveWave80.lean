/-
  TDLean.Audit.ConstructiveWave80 -- axiom guards for: Constructive ladder --
  the geometric expansion of `1/(w − z)` on the circle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGeom

/-! ### Constructive ladder -- `1/(γ − z) = Σ (ub)ⁿ b + (ub)ᴺ/(γ − z)`; `‖ub‖ ≤ 1/2`;
`bⁿ⁺¹ γ' = 2πi (m+1)ⁿ e(−nt)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pow_le_qpw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_le_qpw

/-- info: 'TDLean.Constructive.Cx.pow_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ofQ

/-- info: 'TDLean.Constructive.Cx.pow_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ee

/-- info: 'TDLean.Constructive.Cx.ab_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ab_one

/-- info: 'TDLean.Constructive.Cx.norm_bt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_bt_le

/-- info: 'TDLean.Constructive.Cx.hz_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hz_half

/-- info: 'TDLean.Constructive.Cx.norm_ub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ub

/-- info: 'TDLean.Constructive.Cx.civ_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.civ_step

/-- info: 'TDLean.Constructive.Cx.civ_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.civ_expand

/-- info: 'TDLean.Constructive.Cx.pow_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_term

/-- info: 'TDLean.Constructive.Cx.bdp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdp
