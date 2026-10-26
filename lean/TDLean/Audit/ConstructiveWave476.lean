/-
  TDLean.Audit.ConstructiveWave476 -- axiom guards for: W476 (Hardy G7o): the gap.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyGap

/-! ### W476 (Hardy G7o): the gap

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budget

/-- info: 'TDLean.Constructive.Cx.P_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P_low

/-- info: 'TDLean.Constructive.Cx.A4_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A4_ge

/-- info: 'TDLean.Constructive.Cx.A2_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A2_ge

/-- info: 'TDLean.Constructive.Cx.A135_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A135_ge

/-- info: 'TDLean.Constructive.Cx.K_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_small

/-- info: 'TDLean.Constructive.Cx.hardy_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hardy_gap

