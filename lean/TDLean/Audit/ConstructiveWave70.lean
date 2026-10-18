/-
  TDLean.Audit.ConstructiveWave70 -- axiom guards for: Constructive ladder --
  the continued `ζ'` agrees with `ζ'` on `Re s > 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaDerivAgree

/-! ### Constructive ladder -- derivatives are unique; `ζ' = ζ_C'` on `Re s > 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.deriv_unique_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_unique_core

/-- info: 'TDLean.Constructive.Cx.zstrip_of_zhalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zstrip_of_zhalf

/-- info: 'TDLean.Constructive.Cx.pdom_of_zhalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdom_of_zhalf

/-- info: 'TDLean.Constructive.Cx.zhalf_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zhalf_shift

/-- info: 'TDLean.Constructive.Cx.norm_shift_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_shift_le

/-- info: 'TDLean.Constructive.Cx.cdom_of_zhalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cdom_of_zhalf

/-- info: 'TDLean.Constructive.Cx.zetaCD_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaCD_eqv

/-- info: 'TDLean.Constructive.Cx.zetaD_eq_zetaCD_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_eq_zetaCD_core

/-- info: 'TDLean.Constructive.Cx.zetaD_eq_zetaCD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_eq_zetaCD
