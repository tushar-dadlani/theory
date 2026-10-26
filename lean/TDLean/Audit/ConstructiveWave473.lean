/-
  TDLean.Audit.ConstructiveWave473 -- axiom guards for: W473 (Hardy G7l): the window.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyWin

/-! ### W473 (Hardy G7l): the window

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hardy_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hardy_window

