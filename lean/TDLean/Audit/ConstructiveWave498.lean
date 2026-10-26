/-
  TDLean.Audit.ConstructiveWave498 -- axiom guards for: P3b (Selberg): Hardy kernel on a horizontal line, extending intervals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKern

/-! ### P3b (Selberg): Hardy kernel on a horizontal line, extending intervals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HT_line_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_line_bd

/-- info: 'TDLean.Constructive.Cx.intI_ext_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_ext_close

