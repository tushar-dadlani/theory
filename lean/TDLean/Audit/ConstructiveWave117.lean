/-
  TDLean.Audit.ConstructiveWave117 -- axiom guards for: Constructive ladder --
  the Riemann hypothesis and Robin's inequality, stated.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRH

/-! ### Constructive ladder -- statements

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_eq
