/-
  TDLean.Audit.ConstructiveWave53 -- axiom guards for: Constructive ladder -- `ζ'` on
  `Re s ≥ 1 + 1/(j+1)`, and the sharp `exp` remainder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaDeriv

/-! ### Constructive ladder -- `‖eʷ − 1 − w‖ ≤ ‖w‖² e^{‖w‖}`; `ζ` differentiable with a modulus

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.esum_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.esum_le_exp

/-- info: 'TDLean.Constructive.Cx.exp_rem_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem_sharp

/-- info: 'TDLean.Constructive.R.lnat_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_le_exp

/-- info: 'TDLean.Constructive.Cx.zterm_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zterm_rem

/-- info: 'TDLean.Constructive.Cx.gterm_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gterm_bound

/-- info: 'TDLean.Constructive.Cx.zetaD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD

/-- info: 'TDLean.Constructive.Cx.zetaD_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_spec

/-- info: 'TDLean.Constructive.Cx.zetaD_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_eqv

/-- info: 'TDLean.Constructive.Cx.rsum_rpow_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsum_rpow_le'

/-- info: 'TDLean.Constructive.Cx.zsum_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsum_rem

/-- info: 'TDLean.Constructive.Cx.zeta_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_rem

/-- info: 'TDLean.Constructive.Cx.zeta_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_hasDeriv
