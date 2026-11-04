/-
  TDLean.Audit.ConstructiveWave707 -- axiom guards for: Selberg phase H2e, the remaining reals as rationals (W707).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelRat

/-! ### W707

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sqrt_le_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqrt_le_mq

/-- info: 'TDLean.Constructive.Cx.C13q_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.C13q_nn

/-- info: 'TDLean.Constructive.Cx.SbE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SbE_le

/-- info: 'TDLean.Constructive.Cx.q2E_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E_le
