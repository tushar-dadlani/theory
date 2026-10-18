/-
  TDLean.Audit.ConstructiveWave92 -- axiom guards for: Constructive ladder --
  the theta-form of Newman's function is differentiable.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaHolo

/-! ### Constructive ladder -- Phi = -zeta'/zeta - R and Psi = Phi - 1/(s-1) differentiable

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.phiTheta_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phiTheta_holo

/-- info: 'TDLean.Constructive.Cx.phiTheta_eq_PhiC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phiTheta_eq_PhiC

/-- info: 'TDLean.Constructive.Cx.psiTheta_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiTheta_holo

/-- info: 'TDLean.Constructive.Cx.psiTheta_eq_PsiOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiTheta_eq_PsiOne
