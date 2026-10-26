/-
  TDLean.Audit.ConstructiveWave472 -- axiom guards for: W472 (Hardy G7k): from the gap to a zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyFin

/-! ### W472 (Hardy G7k): from the gap to a zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.cos_lowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_lowP

/-- info: 'TDLean.Constructive.Cx.zero_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_between

/-- info: 'TDLean.Constructive.Cx.hardy_of_gap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hardy_of_gap

