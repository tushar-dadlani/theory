/-
  TDLean.Audit.ConstructiveWave544 -- axiom guards for: W544: sliding windows and the counting inequality (Selberg C2).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCount

/-! ### W544: sliding windows and the counting inequality (Selberg C2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sub_le_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_le_s

/-- info: 'TDLean.Constructive.Cx.pre_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pre_mono

/-- info: 'TDLean.Constructive.Cx.win_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_lo

/-- info: 'TDLean.Constructive.Cx.win_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_hi

/-- info: 'TDLean.Constructive.Cx.cnt_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cnt_lb

