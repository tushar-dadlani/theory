/-
  TDLean.Audit.ConstructiveWave130 -- axiom guards for: Constructive ladder --
  the Mellin transform of psi.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMellin

/-! ### Constructive ladder -- `π^{−w} Γ(w) ζ(2w) = ∫_ℝ ψ(e^u) e^{wu} du`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.exp_Lm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_Lm

/-- info: 'TDLean.Constructive.R.Lm_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lm_le_pow

/-- info: 'TDLean.Constructive.R.sig_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sig_le_exp

/-- info: 'TDLean.Constructive.thexp_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.thexp_left

/-- info: 'TDLean.Constructive.thexp_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.thexp_right

/-- info: 'TDLean.Constructive.Cx.thT_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thT_tpb

/-- info: 'TDLean.Constructive.Cx.thT_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thT_locuc

/-- info: 'TDLean.Constructive.Cx.thT_LInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thT_LInt

/-- info: 'TDLean.Constructive.Cx.dLim_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_zeta

/-- info: 'TDLean.Constructive.Cx.mellin_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mellin_psi
