/-
  TDLean.Audit.ConstructiveWave396 -- axiom guards for: Constructive ladder -- W396: the Perron kernel 1/s around rectangles of any width.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPerron1

/-! ### Constructive ladder -- W396: the Perron kernel 1/s around rectangles of any width

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rint_sub_right2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sub_right2

/-- info: 'TDLean.Constructive.Cx.rint_add_left2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_add_left2

/-- info: 'TDLean.Constructive.Cx.cauchyB1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchyB1

/-- info: 'TDLean.Constructive.Cx.perron1_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perron1_pos

/-- info: 'TDLean.Constructive.Cx.perron1_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perron1_neg

