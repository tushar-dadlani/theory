/-
  TDLean.Audit.ConstructiveWave227 -- axiom guards for: Constructive ladder --
  a monic polynomial bounded below along a well-chosen line

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyLine

/-- info: 'TDLean.Constructive.Cx.nearB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nearB

/-- info: 'TDLean.Constructive.Cx.near_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_bd

/-- info: 'TDLean.Constructive.Cx.far_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_bd

/-- info: 'TDLean.Constructive.Cx.im_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sq_le

/-- info: 'TDLean.Constructive.Cx.sq_le_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_le_of_abs

/-- info: 'TDLean.Constructive.Cx.poly_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_line
