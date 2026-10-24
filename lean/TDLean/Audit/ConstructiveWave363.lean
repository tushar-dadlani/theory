/-
  TDLean.Audit.ConstructiveWave363 -- axiom guards for: Constructive ladder -- W363: M(X) with an explicit error.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMuRate

/-! ### Constructive ladder -- W363: M(X) with an explicit error

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mu_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_rate

/-- info: 'TDLean.Constructive.Cx.mu1_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_rate

/-- info: 'TDLean.Constructive.Cx.m1_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m1_diff

/-- info: 'TDLean.Constructive.Cx.mu_of_mu1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_of_mu1
