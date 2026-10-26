/-
  TDLean.Audit.ConstructiveWave470 -- axiom guards for: W470 (Hardy G7i): the core inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyCore

/-! ### W470 (Hardy G7i): the core inequality

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.upper_bd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upper_bd

/-- info: 'TDLean.Constructive.Cx.lower_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lower_bd

/-- info: 'TDLean.Constructive.Cx.hardy_core' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hardy_core

/-- info: 'TDLean.Constructive.Cx.le_gap_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_gap_false

