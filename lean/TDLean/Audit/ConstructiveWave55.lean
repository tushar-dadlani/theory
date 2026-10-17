/-
  TDLean.Audit.ConstructiveWave55 -- axiom guards for: Constructive ladder -- `ζ` differentiable
  away from `1`, with a simple pole of residue `1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaPole

/-! ### Constructive ladder -- `(1/(s−1))' = −1/(s−1)²`; `‖(s−1)ζ(s) − 1‖ ≤ B ‖s−1‖`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_inv_le

/-- info: 'TDLean.Constructive.Cx.inv_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_rem

/-- info: 'TDLean.Constructive.Cx.pinv_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pinv_hasDeriv

/-- info: 'TDLean.Constructive.Cx.zetaC_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_hasDeriv

/-- info: 'TDLean.Constructive.Cx.eta_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_norm_le

/-- info: 'TDLean.Constructive.Cx.zetaC_residue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_residue
