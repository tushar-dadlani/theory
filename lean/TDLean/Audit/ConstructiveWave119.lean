/-
  TDLean.Audit.ConstructiveWave119 -- axiom guards for: Constructive ladder --
  the primorial and Nicolas's criterion.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPrimorial

/-! ### Constructive ladder -- the primorial

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.theta_primorial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_primorial

/-- info: 'TDLean.Constructive.Cx.primorial_log_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.primorial_log_le
