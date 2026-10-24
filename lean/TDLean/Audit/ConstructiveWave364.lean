/-
  TDLean.Audit.ConstructiveWave364 -- axiom guards for: Constructive ladder -- W364: M(X) in terms of X alone.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensX

/-! ### Constructive ladder -- W364: M(X) in terms of X alone

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mertens_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_X

/-- info: 'TDLean.Constructive.Cx.mu_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_X

/-- info: 'TDLean.Constructive.Cx.mertN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertN_eq
