/-
  TDLean.Audit.ConstructiveWave331 -- axiom guards for: Constructive ladder -- W331: EF9g, the explicit formula for psi_1 with the sharp per-box remainder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFSharpPsi

/-! ### Constructive ladder -- W331: EF9g, the explicit formula for psi_1 with the sharp per-box remainder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psi1_explicit_bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_explicit_bs
