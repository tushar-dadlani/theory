/-
  TDLean.Audit.ConstructiveWave1168 -- axiom guards for: the identity along chains (twch_zero); Move 18 Θ link

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaQ

/-! ### W1168

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.twch_lo0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twch_lo0

/-- info: 'TDLean.Constructive.Cx.twch_half_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twch_half_ok

/-- info: 'TDLean.Constructive.Cx.twch_lo_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twch_lo_nonneg

/-- info: 'TDLean.Constructive.Cx.twch_box_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twch_box_in

/-- info: 'TDLean.Constructive.Cx.twch_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twch_zero
