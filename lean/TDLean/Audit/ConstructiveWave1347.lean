/-
  TDLean.Audit.ConstructiveWave1347 -- axiom guards for: W1347: Functional equation up to the root number.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLMellin4

/-! ### W1347: Functional equation up to the root number

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.eps2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps2_alg

/-- info: 'TDLean.Constructive.Cx.half_exp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_exp_alg

/-- info: 'TDLean.Constructive.Cx.PsiNc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiNc

/-- info: 'TDLean.Constructive.Cx.PsiN_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiN_respects

/-- info: 'TDLean.Constructive.Cx.theta_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_twice

/-- info: 'TDLean.Constructive.Cx.eps_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_sq

/-- info: 'TDLean.Constructive.Cx.LamChi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi

/-- info: 'TDLean.Constructive.Cx.LamChi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_eq

/-- info: 'TDLean.Constructive.Cx.symm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.symm_alg

/-- info: 'TDLean.Constructive.Cx.LamChi_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_symm

