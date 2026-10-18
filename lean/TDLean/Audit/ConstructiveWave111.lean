/-
  TDLean.Audit.ConstructiveWave111 -- axiom guards for: Constructive ladder --
  pointwise bounds on Newman's contour.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanEst

/-! ### Constructive ladder -- pointwise bounds on Newman's contour

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gt_sub_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gt_sub_tsum

/-- info: 'TDLean.Constructive.Cx.nF_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nF_right

/-- info: 'TDLean.Constructive.Cx.nFk_topB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nFk_topB

/-- info: 'TDLean.Constructive.Cx.nFk_rightB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nFk_rightB

/-- info: 'TDLean.Constructive.Cx.small_xe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.small_xe

/-- info: 'TDLean.Constructive.Cx.gH_topA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gH_topA

/-- info: 'TDLean.Constructive.Cx.gH_leftA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gH_leftA

/-- info: 'TDLean.Constructive.Cx.tsum_topW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_topW

/-- info: 'TDLean.Constructive.Cx.tsum_leftW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_leftW
