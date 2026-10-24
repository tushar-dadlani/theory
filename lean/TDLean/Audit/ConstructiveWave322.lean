/-
  TDLean.Audit.ConstructiveWave322 -- axiom guards for: Constructive ladder -- W322: explicit formula EF7d-g, the explicit formula for psi_1 with explicit remainder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFJoin3

/-! ### Constructive ladder -- W322: explicit formula EF7d-g, the explicit formula for psi_1 with explicit remainder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.join_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.join_gen

/-- info: 'TDLean.Constructive.Cx.fin3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin3

/-- info: 'TDLean.Constructive.Cx.psi1_explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_explicit
