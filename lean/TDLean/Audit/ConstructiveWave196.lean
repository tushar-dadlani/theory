/-
  TDLean.Audit.ConstructiveWave196 -- axiom guards for: Constructive ladder --
  zero count from the right half contour

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRightHalf

/-- info: 'TDLean.Constructive.Cx.rh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_alg

/-- info: 'TDLean.Constructive.Cx.side_refl2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_refl2

/-- info: 'TDLean.Constructive.Cx.hp_gu2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_gu2

/-- info: 'TDLean.Constructive.Cx.quarter_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_refl

/-- info: 'TDLean.Constructive.Cx.rint_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_right

/-- info: 'TDLean.Constructive.Cx.xiCount_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCount_right

/-- info: 'TDLean.Constructive.Cx.subback_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subback_alg

/-- info: 'TDLean.Constructive.Cx.of_sub_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.of_sub_eqv

/-- info: 'TDLean.Constructive.Cx.xi_side_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_side_h

/-- info: 'TDLean.Constructive.Cx.xi_side_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_side_v
