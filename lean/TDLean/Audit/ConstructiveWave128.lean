/-
  TDLean.Audit.ConstructiveWave128 -- axiom guards for: Constructive ladder --
  the scaling of Gamma.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGammaScale

/-! ### Constructive ladder -- `λ^{−s} Γ(s)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.le_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_cases

/-- info: 'TDLean.Constructive.Cx.gexp_two_sided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gexp_two_sided

/-- info: 'TDLean.Constructive.Cx.gu_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_tdecay

/-- info: 'TDLean.Constructive.Cx.gu_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_locuc

/-- info: 'TDLean.Constructive.Cx.gL_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_refl

/-- info: 'TDLean.Constructive.Cx.Gam_eq_LInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_eq_LInt

/-- info: 'TDLean.Constructive.Cx.LInt_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_cmul

/-- info: 'TDLean.Constructive.Cx.Gam_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_scale
