/-
  TDLean.Audit.ConstructiveWave423 -- axiom guards for: W423: the convexity rectangle for Lindeloef.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLindRect

/-! ### W423: the convexity rectangle for Lindeloef

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lwK_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwK_respects

/-- info: 'TDLean.Constructive.Cx.lwK_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwK_re

/-- info: 'TDLean.Constructive.Cx.lwK_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lwK_self

/-- info: 'TDLean.Constructive.Cx.lW_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lW_bd

/-- info: 'TDLean.Constructive.Cx.q_y01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_y01

/-- info: 'TDLean.Constructive.Cx.sq_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_quarter

/-- info: 'TDLean.Constructive.Cx.q_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_side

/-- info: 'TDLean.Constructive.Cx.side_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_left

/-- info: 'TDLean.Constructive.Cx.side_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_right

/-- info: 'TDLean.Constructive.Cx.side_tb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_tb

/-- info: 'TDLean.Constructive.Cx.lind_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_core

