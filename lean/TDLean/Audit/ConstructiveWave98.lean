/-
  TDLean.Audit.ConstructiveWave98 -- axiom guards for: Constructive ladder --
  Cauchy's theorem for rectangles.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRectCauchy

/-! ### Constructive ladder -- quadrisection without continuity of the derivative

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Q.mid_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.mid_gt

/-- info: 'TDLean.Constructive.Q.mid_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.mid_lt

/-- info: 'TDLean.Constructive.Cx.base_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.base_bound

/-- info: 'TDLean.Constructive.Cx.quad_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_bound

/-- info: 'TDLean.Constructive.Cx.rect_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rect_cauchy
