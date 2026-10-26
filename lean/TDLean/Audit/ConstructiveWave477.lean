/-
  TDLean.Audit.ConstructiveWave477 -- axiom guards for: W477 (Hardy): infinitely many zeros of zeta on the critical line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyThm

/-! ### W477 (Hardy): infinitely many zeros of zeta on the critical line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hardy_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hardy_inf

