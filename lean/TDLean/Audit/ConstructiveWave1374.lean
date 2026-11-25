/-
  TDLean.Audit.ConstructiveWave1374 -- axiom guards for: W1374: a lower bound along a whole line for any holomorphic function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGoodLine1

/-! ### W1374: a lower bound along a whole line for any holomorphic function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q910_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q910_le4

/-- info: 'TDLean.Constructive.Cx.im_sub_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sub_abs

/-- info: 'TDLean.Constructive.Cx.two_minus_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_minus_one

/-- info: 'TDLean.Constructive.Cx.line_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_sep

/-- info: 'TDLean.Constructive.Cx.holo_line_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_line_low

