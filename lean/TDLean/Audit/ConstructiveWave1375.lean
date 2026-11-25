/-
  TDLean.Audit.ConstructiveWave1375 -- axiom guards for: W1375: a good line for the model of any holomorphic function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGoodLine2

/-! ### W1375: a good line for the model of any holomorphic function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.holo_line2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_line2

