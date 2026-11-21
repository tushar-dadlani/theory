/-
  TDLean.Audit.ConstructiveWave1162 -- axiom guards for: RH in window form (rh_iff_window); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinRH

/-! ### W1162

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WinBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WinBd

/-- info: 'TDLean.Constructive.Cx.rh_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_window

/-- info: 'TDLean.Constructive.Cx.window_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.window_rh

/-- info: 'TDLean.Constructive.Cx.rh_iff_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_window
