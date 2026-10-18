/-
  TDLean.Audit.ConstructiveWave60 -- axiom guards for: Constructive ladder -- explicit lower
  bounds for `|ζ|` near the line `Re s = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaNear

/-! ### Constructive ladder -- `|ζ(σ+it)| ≥ c(m, T)/2` for `|σ − 1| ≤ ρ(m, T)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_respects

/-- info: 'TDLean.Constructive.Cx.zetaC_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_strip

/-- info: 'TDLean.Constructive.Cx.lineC_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineC_le_one

/-- info: 'TDLean.Constructive.Cx.nearRho_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nearRho_le

/-- info: 'TDLean.Constructive.Cx.nearRho_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nearRho_lip

/-- info: 'TDLean.Constructive.Cx.near_lower_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_lower_re

/-- info: 'TDLean.Constructive.Cx.near_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_abs_le

/-- info: 'TDLean.Constructive.Cx.near_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_dom

/-- info: 'TDLean.Constructive.Cx.zeta_near_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_near_lower
