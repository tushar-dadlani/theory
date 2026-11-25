/-
  TDLean.Audit.ConstructiveWave1381 -- axiom guards for: Top edge from bottom edge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl13

/-! ### Top edge from bottom edge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.top_of_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_of_bot

/-- info: 'TDLean.Constructive.Cx.bdlow_lam_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdlow_lam_bot

/-- info: 'TDLean.Constructive.Cx.bdlow_lamO_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdlow_lamO_bot

