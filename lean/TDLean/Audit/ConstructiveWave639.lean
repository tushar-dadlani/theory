/-
  TDLean.Audit.ConstructiveWave639 -- axiom guards for: Turing's bound in moment form with explicit error terms (W639).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringBound

/-! ### Turing's bound in moment form with explicit error terms (W639)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.turing_moment_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_bound

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT
