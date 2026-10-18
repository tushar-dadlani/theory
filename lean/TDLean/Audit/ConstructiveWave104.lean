/-
  TDLean.Audit.ConstructiveWave104 -- axiom guards for: Constructive ladder --
  Newman's kernel on the rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanKernel

/-! ### Constructive ladder -- bounds of 1/z + z/R^2 on the sides of the rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nq_R2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nq_R2

/-- info: 'TDLean.Constructive.Cx.wK_dsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wK_dsq

/-- info: 'TDLean.Constructive.Cx.W_le_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W_le_q

/-- info: 'TDLean.Constructive.Cx.q_sub_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sub_W

/-- info: 'TDLean.Constructive.Cx.nkern_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nkern_top

/-- info: 'TDLean.Constructive.Cx.nkern_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nkern_right

/-- info: 'TDLean.Constructive.Cx.nkern_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nkern_far
