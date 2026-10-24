/-
  TDLean.Audit.ConstructiveWave348 -- axiom guards for: Constructive ladder -- W348: EF11g, zeta' through Cauchy's estimate.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaDNear1

/-! ### Constructive ladder -- W348: EF11g, zeta' through Cauchy's estimate

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zetaD_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_cauchy
