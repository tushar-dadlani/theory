/-
  TDLean.Audit.ConstructiveWave550 -- axiom guards for: W550: H does not depend on the box; |H(u)| <= b_HD e^{-|Re u|/4} with b_HD box-free; bline box-free (Selberg Fx2-3).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHbox

/-! ### W550: H does not depend on the box; |H(u)| <= b_HD e^{-|Re u|/4} with b_HD box-free; bline box-free (Selberg Fx2-3)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HT_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_box

/-- info: 'TDLean.Constructive.Cx.HT_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_abs_le

/-- info: 'TDLean.Constructive.Cx.box_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_of_abs

/-- info: 'TDLean.Constructive.Cx.HT_line_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_line_bd

