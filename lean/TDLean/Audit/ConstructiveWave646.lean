/-
  TDLean.Audit.ConstructiveWave646 -- axiom guards for: Turing's bound with a partial list of zeros (W646).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringPartial

/-! ### Turing's bound with a partial list of zeros (W646)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tp_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_lo

/-- info: 'TDLean.Constructive.Cx.tp_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_hi

/-- info: 'TDLean.Constructive.Cx.turing_partial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_partial
