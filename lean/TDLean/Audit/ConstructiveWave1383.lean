/-
  TDLean.Audit.ConstructiveWave1383 -- axiom guards for: Explicit formula with a good bottom edge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl15

/-! ### Explicit formula with a good bottom edge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.expl_good_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_good_lam

/-- info: 'TDLean.Constructive.Cx.expl_good_lamO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_good_lamO

