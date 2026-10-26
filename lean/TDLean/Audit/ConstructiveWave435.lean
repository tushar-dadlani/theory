/-
  TDLean.Audit.ConstructiveWave435 -- axiom guards for: W435 Hurwitz boxes.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHurBox

/-! ### W435 Hurwitz boxes

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pgv_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pgv_far

/-- info: 'TDLean.Constructive.Cx.hbox_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hbox_in

/-- info: 'TDLean.Constructive.Cx.hbox_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hbox_sub

/-- info: 'TDLean.Constructive.Cx.hbox_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hbox_edge

